# Round 6 · One prime population, tensor selectors and specialization repeats

12 December 2026 · Gate C 0/6 · HIGH research leverage proposed. [Active corrections](../../wave-20/ACTIVE_ERRATA.md) · [Round 5](ROUND5_REPORT.md) · [notebook](LAB_NOTEBOOK.md) · [replay](replay_r6.txt). These are paper proofs and finite certificates awaiting independent review. No new result has passed the cross-family audit yet.

## 1. LOAD-BEARING PROVED

### 1.1 PROVED-FULL · A short relation removes the second prime population

**Result.** Use the even binary icosahedral doublets over the rationals with scalar complex conjugation, their fixed Dirichlet twists as in [Lane 2 Round 7](../../wave-20/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate.md#L12-L111), and also the actual untwisted 41959 virtual function of §1.2. Write $L$ for the raw function and $\beta$ for the real part of any pole. Set $X_\lambda=1+|\Im\lambda|$, $J_\lambda=\sum_{k\ge1}\max(4,\log X_\lambda)^{k-1}|[L]_{\lambda,-k}|$ and $M_\pm(R)=\sum_{R\le\pm\Im\lambda<2R}J_\lambda^2$, once per location. For every such pole with **$\beta>333/400$**, for each end and every $\nu>0$,
$$
 \limsup_{R\to\infty}R^{1-2\beta+\nu}M_\pm(R)=\infty,\qquad
 \limsup_{\pm\Im\lambda\to\infty}X_\lambda^{1-\beta+\nu}J_\lambda=\infty. \tag{1}
$$
This passes $5/6$ using the ordinary-prime population already employed there. It gives no lower bound on the real part of an existing pole.

**New elementary ingredient.** For fixed $1/2<\Re\rho<1$, nonzero $c$, fixed finite trace and determinant alphabets and a fixed finite $\mathcal C\subset\mathbb C$, consider distinct integers $p\in[c_0X,X]$, $c_0>0$, satisfying
$$
 c\left(a_p p^\rho-\Delta_p-p^{2\rho-1}\right)=
 \sum_{z\in\mathcal C}m_{p,z} z,\qquad m_{p,z}\in\mathbb Z,\quad |m_{p,z}|\le X. \tag{2}
$$
For each fixed $A>0$ there are $O_A(X/\log^A X)$ such integers. In fact there is a power saving. Let $h=|\mathcal C|$, $m=3h+2$, $0<\xi<1/(2m)$. A length $X^\xi$ interval cannot eventually contain m of the same trace and determinant. Write them $P+t_i$, $0\le t_i\le X^\xi$ with integer P. Use the $(\lfloor\sqrt X\rfloor+1)^m$ integer vectors with entries in $[0,\sqrt X]$, mapping to the sum of entries and the h sums against the counts in (2). There are $O_m(X^{(1+3h)/2})$ possible images. Subtract a collision. The resulting integers $b_i$, not all zero, have sum zero and absolute values at most $\sqrt X$ and kill every count column.

Take the first nonzero $S_k=\sum b_it_i^k$. The ordinary Vandermonde gives $1\le k<m$ and $|S_k|\ge1$. For either $\gamma=\rho,2\rho-1$,
$$
 \sum b_i(P+t_i)^\gamma=P^{\gamma-k}
 \left(\binom{\gamma}{k}S_k+O_{\rho,m,c_0}(X^{-1/2+m\xi})\right).
$$
The binomials are nonzero and the error is relative $o(1)$ even for $|S_k|=1$. For nonzero trace the first power dominates by $P^{1-\beta}$ in magnitude. At trace zero the second survives alone. This contradicts (2) summed against b. Partitioning into such intervals proves $O(X^{1-\xi})$. Neither algebraicity of the letters nor separation of their linear combinations is needed. The proof uses small **integer** coefficients for the attained values.

**How to obtain (2).** Here are the analytic inputs, the descent and the point where the argument differs. Suppose either positive-end conclusion fails at $\rho$ of order j, leading Laurent coefficient c. The degree-ten denominator gives $O(R\log R)$ pole locations, so after reducing $\nu$ one has $M_+(R)\ll R^{2\beta-1-\nu}$. The [fixed-angle leading bracket](../../wave-20/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L105-L115) gives for all fixed coprime positive u,v away from the conductor N
$$
 A_v(u)=[v^{2s-1}L_{u/v}]_{\rho,-j}
 =[\epsilon N^{s-1/2}u^{2s-1}L^\vee_{-v/(Nu)}]_{\rho,-j}=B_u^{v\bmod N}(v). \tag{3}
$$
Subscripts use phase $\exp(-2\pi i n\alpha)$, $\epsilon=(-1)^eW$ for shift e and root number W. In B prescribe the numerator modulo u and N separately. The reflected raw principal norms on the right satisfy $J_\lambda\ll X_\lambda^{1-2\Re\lambda}J_{1-\bar\lambda}$ by Stirling on radius $2/\max(4,\log X_\lambda)$. Thus the block sum of $X_\lambda^{\Re\lambda}J_\lambda$ costs $O(R^{\beta+1/2-\nu/2}\sqrt{\log R})$. The normalized fixed-angle inverse Mellin bracket is $O(v_0^{-\beta+\nu/3})$ at angular scale $v_0\downarrow0$ by the cited boundary calculation, so is regular at the seed after forward transformation. The factor $(uv)^{s-1/2}$ is applied before extraction. No uniformity in u,v or twisted pole orders is used.

Put $d=1-\beta$, $a=27/40$, and choose $\max(0,10d-1)<\theta<a$. The [fixed-point twist bound](../../wave-20/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L39-L60) on a block of prime moduli of size X is $X^{\max(1/2+3d,10d)+o(1)}$ total nonprincipal frequencies. Its input is a finite list of degree-ten entire monomial denominators, of twisted conductor $Dq^{10}$ at moving q. The reflected transition block with mollifier length $X^\lambda$ costs $X^{10d+2\lambda+o(1)}$ at the upper endpoint. Take $\lambda$ small after fixing the margins. Separating the fixed part of an additive phase by CRT and its fixed unit characters preserves the bound. Thus outside $O(X^{1-\eta})$ primes, for some $\eta>0$, all the rows below have at most $X^\theta$ frequencies, including the constant. This applies to $A_q$, every $B_q^t$ with t a unit modulo N, and charts of $A_{\ell q}$ with the argument fixed modulo $\ell$ and varying on units modulo q, for any fixed finite multiplier list.

Use [the upper integral for ordinary primes](../../wave-20/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate.md#L40-L55) from Konyagin–Pomerance–Shparlinski §3. The integral used through a is
$$
 .01005+.005(21.535)+\tfrac{14}{13}\log(472/420)+8\log(2.4/2.325)<.4975.
$$
The total log charge above the square root is $(1/2+o(1))X$, each prime predecessor contributing at most $\log X$. Hence $\gg X/\log X$ primes $q\in[10^{-4}X,X]$ have $q-1=rD$, r prime $>X^a$. We **never subtract** the projective involutions.

For clarity the following details check closure of the [two-color recursion](../../wave-20/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate.md#L56-L96) with the extra unscaled row.

* Color r independently red or blue. Each q shares r with $O(X^{1-a})$ others, so Chebyshev and dyadic summability give both colors positive relative density in all large dyadic blocks. Retain a most frequent unit class w modulo N for each block and color. The lower block has scale $Y=2^{\lfloor xi\rfloor}$ for $X=2^i$ and fixed $x<1$ close enough to one that $x-1+a>\theta$ and $3(1-a)<2x-1$.
* For each t select a prime $\ell\equiv t/w\bmod N$ from a fixed finite list so both lower colors have positive relative density in every unit class modulo $\ell$. Indeed choose J candidate primes with $\sum1/(\ell-1)>2\log(4/\delta)$ for density lower bound $\delta$. Otherwise assign a failing class and color to each with count below $\delta Y/(4J\log Y)$. One color receives half the reciprocal sum or more. After deleting its designated classes at least $3\delta/4$ density remains, while CRT and the prime number theorem for that fixed product give at most $\delta/4+o(1)$. **For $t=w$ use $\ell=1$ instead**, with a single unrestricted chart and no deletion. This choice explicitly retains $A_q$ itself.
* Sample upper $A_{\ell q}$ charts on lower p in the specified residue class. The right sides are $B_p^t(\ell q)$. Sample upper $B_q^t$ on $\ell' p$ using the lower multiplier for t, giving the lower chart of $A_{\ell' p}(q)$. All these samples work with either lower color, including multiplier one. The index scales eventually separate. Choose multipliers before rank deletions. Use every needed chart in the finite base of the recursion.
* For each lower sample the fourth moment over nonprincipal characters of the normalized sum, summed over upper moduli, is $O(X^{2-2x+o(1)})$ by the multiplicative large sieve on products of two samples, of multiplicity at most two. Thus after power-saving deletions this moment per row is $\le X^{1-2x+\eta'}$ for sufficiently small $\eta'>0$. Choose the lists inductively using the retained lower samples. The finite choices and strict margins allow a fixed fractional retention at every step. On log residues modulo D the relative discrepancy is at most $D^{3/4}X^{(1-2x+\eta')/4}=o(1)$. Each fiber has $\gg X^{x-1+a}/\log X>2X^\theta$ distinct log residues modulo r since sample integers are distinct and smaller than q. Every union of two possible Fourier supports has full column rank there after grouping by r-frequency and then inverting in D. The prime Fourier minor theorem applies on each fiber. Dividing a minor by the Vandermonde leaves an integral polynomial whose reduction at $1-\zeta_r$ is $\prod_{i<j}(e_j-e_i)/(j-i)\ne0\bmod r$ for distinct exponents in $[0,r)$.
* Reconstruct blue rows from lower blue samples and red rows initially from lower blue. Resolve the finitely many bottom coefficients in a basis of their span over $\overline{\mathbb Q}$. Work coordinatewise over the fixed number field of these coordinates with the cyclotomic fields of ancestor orders adjoined. For an upper red prime, r divides no blue ancestor order once sufficiently large, by color and the cofactor bound, and is unramified in the fixed field. All automorphisms of $\zeta_r$ extend fixing the sampled right sides and $\zeta_D$ in these coordinates. Uniqueness on unions of supports forces the whole orbit of a nonzero r-frequency, impossible since $r-1>X^\theta$. The red rows therefore depend only on the D-fiber. Switch now to **lower red** samples. Every fiber is hit, so every red value equals an actual lower red value. Iteration ends at one finite set of bottom values.

Average $A_q$ over the units. The local recurrence gives $c(a_q q^\rho-\Delta_q-q^{2\rho-1})/(q-1)$, since the average phase is $-1/(q-1)$ away from multiples and one on them. Multiplying by $q-1$ gives (2) with counts at most q. The short relation now contradicts positive relative density. This drops the target population, the long second sieve and the inequalities $4d<\min(a,b)$. Conjugation gives the other end. The calculation is independent of the false full-rank assertion for medium-factor products.

### 1.2 PROVED-FULL · Virtual poles force every fixed Hankel rank to fail at a geometric rate

Here $P=41959$. Write $H=L(6_s)$ and $G=L(4_s+6_s)$, using raw functions. Take the actual virtual $L_\theta=H^2/G$ with $\theta=\psi^5(2_a)$. It has the scalar odd-at-infinity gamma shift 1 twice. Its completion is [the ratio of the two entire monomial completions](../../wave-20/astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L9-L24), with conductor $P^2$. This argument never uses entirety of $L(4_s)$. The [low-pole certificate](../../wave-20/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md#L216-L270) supplies a pole below height .40.

**Applicability of the moving-angle argument.** At unramified places the eigenvalues are the two fifth powers, hence unitary with product one. At P tame inertia is $C_3$ and $P\equiv1\bmod3$, so Frobenius commutes with inertia and the local image is abelian. There too the Adams operation on the restriction is an actual sum of two characters. In particular there is no invariant at P in the untwisted function. Every primitive character twist retains local factors of degree at most two and conductor $\ll_P q^2$ for twisting modulus q. Brauer continuation for the twists here comes directly from twisting the two monomial inductions. Neither contains a one-dimensional constituent before twisting, so these induced Hecke factors are entire and nonvanishing on the one-line. Their quotient satisfies reflection and has no raw poles outside the open strip, by the two gamma shifts. The local deletion and recurrence bounds for additive twists therefore hold even for twists at P. These facts give exactly the denominator, count, reflection, angular kernel and conductor inputs of [the moving-integer-angle proof, §§5.1–5.3](../../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L164-L251). More explicitly, small mass $M_\pm(R)\ll R^{-1-\nu}$ first makes the integer leading brackets entire, the primitive conductor bound gives the $n^{D+4}$ left-line cost there, and the normalized moving-angle average forces the Mellin integrand containing $(s-1)^2L_\theta(s)$ to be regular beyond the center. The low pole or its reflection contradicts this. Thus for this virtual quotient, unconditionally, $\limsup R^{1+\nu}M_\pm(R)=\infty$ for every $\nu>0$. In particular there are infinitely many poles, without any assumption about finiteness on the critical line. Equation (1) supplies the stronger test for any sufficiently far-right pole.

**The signed rank law.** Put $F(v)=C(2-3v/2)$ with the [split normalization](ROUND5_REPORT.md#L142-L196), $C(s)+D(s)=\Gamma((s+1)/2)^2L(s)$ and D the entire bulk. For $w=-v/(2-v)$ write $F(v)=\sum b_j w^j$ near zero. For integers $h\ge0,n\ge1$ put
$$
 U_n(h)=2^{-n}\sum_{j=1}^n(-1)^j\binom{n-1}{j-1}b_{j+h}
 =[v^n] (1-2/v)^h F(v)=\sum_{i=0}^h\binom hi(-2)^iu_{n+i},\quad u_n=[v^n]F.
$$
The negative Laurent powers from $j<h$ contribute no positive coefficient. For fixed $\kappa\ge0$, $h=\lfloor\kappa n\rfloor$, take **the same h throughout** the Hankel matrix $K_n=(U_{n+i+j}(h))_{0\le i,j<m_n}$, where $m_n\to\infty$, $m_n=o(n)$. List the weights below with pole multiplicity in decreasing order. For every fixed k starting at 1,
$$
 \boxed{\lim_{n\to\infty}\sigma_k(K_n)^{1/n}=
 \text{k-th largest of }\quad |v_\rho|^{-1}|1-2/v_\rho|^\kappa,\qquad
 v_\rho=2(2-\rho)/3.} \tag{4}
$$
Zero-pad a finite list. This meromorphic statement holds also for either genuine channel. For the virtual channel **every entry is positive**, and the first is at least $15/\sqrt{241}$ by reflection of the low pole. Thus no fixed-rank model approximates these moving signed blocks with supergeometric error, even when allowed to change at every n.

To prove (4), enlarge the coefficient circle to radius R avoiding poles. The remaining matrix costs at most $e^{o(n)}R^{-n}(1+2/R)^h$ in operator norm for $R>1$. Each enclosed pole of order l contributes an exponential $v_\rho^{-n}(1-2/v_\rho)^h$ times $v_\rho^{-i-j}$ times a polynomial in $i+j$ of degree $l-1$. Its coefficients grow at most polynomially in n and its top coefficient is a fixed nonzero constant by the highest principal part. There is no pole at 0 or 2. In a basis of columns $i^a v_\rho^{-i}$, $0\le a<l$, the middle matrix is block antitriangular within each pole, with fixed nonzero anti-diagonal after extracting the exponential. Both it and its inverse after this extraction have polynomial norm. The total finite column matrix has norm $e^{o(n)}$ and a bounded left inverse from its first finitely many rows by the confluent Vandermonde. These inequalities bound each singular value in both directions, including ties. Choose R with outer error rate below the k-th positive weight and containing every pole at least that large. The zero case follows by sending R to infinity. The distance to rank below k in operator norm is $\sigma_k$.

A concrete distinction follows from [the real-pole escape box](../../wave-20/astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L9-L65). A real virtual pole would force **two** singular-value rates greater than 1 at $\kappa=14$. Indeed for the right pair $\Re\rho> .58$, $|\Im\rho|<2$, the squared weight exceeds $(64964/60164)^{14}(22500/60164)>1$. When every pole is on the line, all rates are at most one for all $\kappa$. This is a spectral test, not a decision that a real pole exists.

### 1.3 PROVED-FULL · Stable integral height of a mixed marked tensor

For each of two finite integral coefficient maps $R_i:\mathbb Z^{m_i}\to\Lambda_i$ take **its actual image** as the codomain, with a chosen basis. Write $h_i$ for the primitive lattice point on the nonzero rational marked line and $t_i=\min\{\|x\|_\infty:R_ix=h_i,\ x\text{ real}\}$. Set $R=R_8^{\otimes3}\otimes R_{48}$ and $h=h_8^{\otimes3}\otimes h_{48}$. Let $H_k$ be the least sup norm of an **integral** lift of $h^{\otimes k}$ for $R^{\otimes k}$. Then
$$
 \boxed{\lim_{k\to\infty}H_k^{1/k}=\max(1,t_8^3t_{48}) .} \tag{5}
$$
The order of limits is important. The frames are fixed first. In particular an arbitrarily bad unmarked covering radius of one factor produces no exponential tax in k.

The real minimum of the product is exactly multiplicative. Tensor the minimizers for the upper bound. For the reverse take real functionals $\ell_i$ with $\ell_i h_i=t_i$ and $\|\ell_iR_i\|_1=1$ by cube duality and tensor these. For each i choose integral vectors spanning $\ker_{\mathbb R}R_i$ and let $A_i$ be the largest coordinate sum of absolute values across this list, zero for an empty list. In a product, copies of these vectors on individual coordinate lines with all other coordinates fixed to standard basis positions span the whole kernel. Indeed split each source into kernel and a complement, then expand the tensor product. Subtract an integral lift from the real optimum and write the difference in this spanning family. Round each coefficient to nearest integer. A fixed output entry sees only the lines through it. Consequently
$$
 \max(1,(t_8^3t_{48})^k)\le H_k\le(t_8^3t_{48})^k+k(3A_8+A_{48})/2 .
$$
Surjectivity onto the image lattices gives the initial lift. No unimodularity or integral spanning of the kernel by the chosen vectors is needed. The primitive line in the product stays primitive by tensoring integral functionals taking value one. The same argument works for any finite multiplicities.

[Exact tensor test](scripts/facts_r6.py). For $R_8=((1,0,0),(0,2,5))$ in row notation, $h_8=(1,1)^t$, the least individual integral height is two via $(1,-2,1)$. Let $R_{48}$ sum eight coordinates and $h_{48}=1$. Spread every entry of $(1,-2,1)^{\otimes3}$ over the eight coordinates by unit digits. Already $H_1=1$ with 64 nonzero entries. The 405 line vectors span dimension 208 on 216 variables. This finite example illustrates the distinction from multiplying individual integral minima.

**Marked flag interpretation.** Let V be one frame in image basis, h primitive, and $aV$ the target evaluations with $ah=q>0$. Take Y the composition of V with the free quotient by $\mathbb Zh$. Then the image of $aV$ on the integer kernel of Y is $q\mathbb Z$, and its real cube image is $[-q/t,q/t]$. Thus the [integral projected price (II)](../../wave-20/astra63_breakthrough_blueprint_v1_review.md#L110-L137) is exactly $t/2$. For the normalized absolute maximal-minor sums, $b(V)=\sum|\det V_J|$ and $b(Y)=\sum|\det[V_I,h]|$ in these coordinates. With d rows of V one has
$$
 t\ \le\ b(Y)/b(V)\ \le\ d\,t . \tag{6}
$$
For the upper bound expand h in the columns using an optimal lift and count each basis d times. For the lower, extend h to a basis and take h last. On each d-subset expand along the last coordinate, after subtracting the optimal combination of the other rows. The sum of absolute values on that adjusted row is $1/t$ by duality. Summing gives $b(V)\le b(Y)/t$. Changing the image lattice silently would change the index in this comparison.

### 1.4 EXACT-COMPUTED · Both degree-eight starts and the integral Wronskian

[Receipts](marks_r6.json) · [symbol and flag construction](scripts/marks_r6.py) · [independent raw action](scripts/verify_r3.py#L169-L215). At $p=3$ the two degree-eight gap triples are $(1,25920,25921)$ and $(6241,320,6561)$. Their signed models identify as 4830bi3 and 2370i3. Use the optimal systems bi1 and i1. The sign masks are 7 and 5 respectively, negative bits in increasing prime order. On the complete sign chart of dimension d, the first B columns generate the image lattice. The following t values are **floors at five decimal places**, fixed by rational primal and dual certificates. Pivot columns are the earliest independent columns. The pivot axis pair is the least positive multiple of h integrally represented there, followed by its coefficient height. The enlarged supports include the prefix.

|chart|d|B|extended|pivot index|pivot axis pair|prefix t|extended t|
|---|---:|---:|---:|---:|---:|---:|---:|
|2370i|34|60|89|1|1, 4827|7.75082|.83079|
|4830bi|31|72|96|2|1, 4427|12.83624|.90734|
|2730k|19|42|569|5|5, 6287|284.16327|.75441|
|3990g|29|60|569|60|10, 667|11.47571|.13102|
|4290u|33|63|666|6|3, 15201|379.65141|.79449|

For each new row the 62 nonzero signed indices give respectively 992 and 1984 all-cusp labels after Walsh expansion. Maximum indices 31050 and 314743 satisfy the $N^{3/2}$ cap. The integral height is one. The sign responses are 768 and 1536, the full responses **12288 and 49152**. The latter equal absolute cup products on the saturated integral Betti planes. To check, intersect the rational modular symbols with all prescribed sign spaces, remove the Eisenstein part by a good $T_l-(l+1)$, and use the restricted coefficient operators of [Round 3](ROUND3_REPORT.md). At a bad prime the action uses $T_p+s_p(W_pT_p+1)$ and the corresponding corrected recurrence. The independent check constructs the complete operator sum on that chart, verifies rank one, response on the eigenline and annihilation of every generator minus its eigenvalue. The Walsh projection kills other signs. The Betti plane is obtained separately by `msfromell` and `mslattice` before `mspetersson`. These equalities concern the optimal systems.

For each LP, the proposed free set J of size $d-1$ and the signs u on its complement are stored. Solve $[V_J,Vu]x=h$ exactly, with u zero on J. Its last coordinate t dominates all $|x_i|$. The last inverse row y has $yh=t$, $\|yV\|_1=1$, proving optimality. Floating search only proposed the face. The first sign pivot sequence is consecutive in each case except 2730k, where 18 is skipped. The indices after the prefix are already one. Thus the price drop here persists **after** saturation and can be measured at the marked real flag. This does not bound an arbitrary marked price using its unmarked index.

For the **full infinity** chart, the [coach Wronskian formula B3](../../coach_reviews/review_02_fable_20261212.md#L146-L158) gives leading absolute coefficient $\Delta_G\prod_{i=1}^{g-1}i!$ in all three tests since the first g columns are independent. In arbitrary rational row coordinates divide the pivot determinant by the column-lattice determinant of the complete Sturm prefix. This removes any row-basis scaling. The successive image indices are as follows.

|level|g|$\Delta_G$|nontrivial enlargements in order|
|---|---:|---:|---|
|110|15|6|16 by 6|
|330|65|34590|66 by 2306, 67 by 5, 68 by 3|
|690|137|10878590160094593022464|138 by 679911885005912063904, then 140, 142, 145, 148 each by 2|

The sign charts above are projections, not rings of principal parts at the infinity cusp. At rank one the integral formal-group test needs the Weil and determinant guards in the [active errata](../../wave-20/ACTIVE_ERRATA.md). No implication from integral closure to a uniform height estimate is used.

### 1.5 PROVED-FULL and EXACT-COMPUTED · Polynomial Brox coordinates on both starts

Use [the Brox grid and period dictionary](../../wave-20/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura.md#L239-L288). For a signed triple $U+V=W$ sort $0,U,W$ as $a<b<c$, with gaps $L=b-a,R=c-b,H=c-a$. Set $d_n=\operatorname{rad}(n)$ on odd n and $4\operatorname{rad}_{odd}(n)$ or $8\operatorname{rad}_{odd}(n)$ on the even gap according as its 2-order equals or exceeds four. For these semistable starts $d_Ld_Rd_H=4N$. A single integer u congruent to the common node at each bad prime with these moduli supplies the full progression $u-a+4N\mathbb Z$. In particular, with $t_0=L/H$, $K=K(t_0), K'=K(1-t_0)$, $w_0=\pi/(4KK')$ and $f=1-E(t_0)/K+w_0$,
$$
 d_E=\left\|\frac{Hf-u+a}{4N}\right\|_{\mathbb R/\mathbb Z},
 \qquad e^{s(U_E)}=\frac{4N}{H w_0}d_E .
$$
Write $t=p^4,C=t-1$, $(F,A,B,D)$ as in [R5 §B1](ROUND5_REPORT.md#L9-L41). At degree eight use $u=F_+^2$ on plus, $u=-t F_-$ on minus. Indeed on minus $W-u=2tC$ and on plus $W-u=0$. At degree 48 choose $k=2,-4$ in R5 cubic order, $W=(A+kB)^3$, and take
$$
 u=D(A+8B)(A+kB)M,\quad
 \begin{array}{c|rr}
 &2&-4\\\hline
 +&-8tC-1&-20tC-1\\
 -&5t^2-10t+4&11t^2-16t+4
 \end{array}
$$
where the table gives M. Indeed $u$ vanishes on the reduced factors of $UW$, and $W-u$ is divisible in $\mathbb Z[p]$ by $p^4 C F(A+kB)$, by expansion. The only prime from 27 is covered by p or C, and $16\mid C$ supplies the entire dyadic requirement. The signed-coordinate conditions are $d_{|U|}\mid u$, $d_{|W|}\mid u$, $d_{|V|}\mid W-u$ regardless of ordering. The coprime reduced polynomial moduli of $UW$ and V have total degree 49. Hence these are the **unique degree at most 48** representatives of the polynomial CRT problem. Their $u/W$ limits are $-2,-5,-5,-11$ in table order. These are exterior reference values before translation by the period, not necessarily the nearest representatives.

[Polynomial quotients and 65 grids](grid_r6.json) · [ball evaluation](scripts/grid_r6.py). On primes 3 through 31 in both signs, respectively 4, 7 and 8 of the 20 grids have negative s at degree eight and the two cubics. At minus 23 the first cubic requires translation by $-2614$ periods from the displayed u, with $e^s$ in $(.00660,.00661)$. Thus a low-degree coordinate need not put the minimizer near translation zero in this sample. The next table encloses each number by its floor in units $10^{-6}$ plus one unit. $\delta_{raw}=16KK'/(4\pi^2 H)$.

|raw gaps|$d_E$|$e^s$|$N\delta_{raw}$|
|---|---:|---:|---:|
|78125, 7168|.368185|.256328|.055401|
|19, 6125|.497305|11.062036|1.770116|
|255879, 121|.151542|.105968|.055645|
|53130 high|.066728|.004606|.005493|
|53130 low|.001727|.026626|1.226686|

At matched conductor the low triple is closer to the grid, whereas the high triple has the smaller size. The period factor separates them in the opposite direction. In $e^s=4\pi N d_E\delta_f$ the exact primal $\delta_f$ is for the optimal curve. Using a raw Frey curve requires the area ratio $\operatorname{area}_{raw}/\operatorname{area}_{opt}$. The two-row comparison at 53130 remains [a projection only](ROUND5_REPORT.md#L101-L109).

### 1.6 PROVED-FULL · Arithmetic repeats of the old simple cofactor

Here $r>1$ is odd, $c=r^{16}+16$, $L_c=\prod_{l^k\parallel c}l^{b(k)}$ with $b(k)=7k/8-1+\gcd(8,k)/8$, and $U_\pm=\prod_{l^k\parallel r^8\pm4}l^{\lfloor k/2\rfloor}$. Delete any fixed finite S by a subscript $\bar S$. There are unbounded such r with
$$
 L_{c,\bar S}\min U_{\pm,\bar S}\gg_S
 c^{277705471854721/4446073260195840}. \tag{7}
$$
The gain over [Round 5 §B5](ROUND5_REPORT.md#L110-L141) is exactly **$1/4446073260195840$ in the exponent**. The more useful change is an explicit specialization and a separate bound on how often moderate primes can produce expensive repeats.

Use the R5 polynomials in the original variable z. Put $q(z)=1+z^{16}/16$, $P=R\circ T$ as in its (7), $E(z)=q(T(z))g(z)$, so
$$
 q(P(z))=E(z)^8J(z),\quad
 d=\deg P=1430241,\quad 7\deg E=b_0=1429344,\quad \deg J=M=21250320.
$$
Here $J(0)=1$ and J is squarefree, by the [R5 derivative gcd](scripts/contacts_r5.py). Along a fixed congruence class of z, P is odd and integral. Write $K=8M$.

**Specialization lemma.** There is a polynomial $Z(x)$ of exact degree K such that $Z\equiv x\bmod J$, $J^8\mid J(Z)$ over $\mathbb Q$, and $Z(0)$ is any preselected admissible integer outside a finite list. Indeed start with x. From a representative B correct modulo $J^j$ replace B by $B+J^j u$ where $u\equiv -(J(B)/J^j)/J'(x)\bmod J$. The derivative is invertible modulo J, and the congruence follows by Taylor expansion. Reduce the answer modulo $J^8$ and add a constant multiple of $J^8$ to prescribe $Z(0)$. Exclude the one value that deletes the top term and the zeros of $P,E,J$. The constant correction spends no extra linear degree. Taking x a multiple of a fixed integer clears the rational denominators and keeps Z in the original progression. At any fixed finite set of places where a unit is needed we may keep $J(x)$ a unit and $E(Z(x))$ at the fixed valuation of $E(Z(0))$ by increasing that integer.

The degree $MK$ polynomial $J(Z)$ has a simple root. At a root of multiplicity e the derivative of Z has order $e-1$ by simplicity of J. Thus repeated roots account for at most $2(K-1)<MK$ total degree. Every simple factor lies away from $J(x)$, whose eighth power divides $J(Z)$, and from $E(Z)$ by coprimality. Select one irreducible simple factor after the fixed progression substitution. Infinitely many primes l divide some value by Schur's elementary argument, avoiding all fixed bad primes, contents, discriminants and relevant resultants. Lift a simple root to order exactly eight by omitting the one forbidden next digit. The free argument may be taken between $l^8$ and $4l^8$ for large l. Hence $|x|\asymp_S l^8$, $|Z(x)|\asymp_S |x|^K$. Use $r=|P(Z(x))|$.

Outside a fixed enlargement of S, $E(Z(x))J(x)l$ to the eighth power divides $q(P(Z(x)))$, with the extra l coming from the residual factor. Fixed missing valuations cost only constants by the progression. Since $b(k)\ge7\lfloor k/8\rfloor$, the loss is at least a constant times $|x|^{K b_0+7M+7/8}$. Equivalently, **the old simple cofactor alone** pays at least $|Z(x)|^{(7M+7/8)/K}$ in eighth-power charges. This exponent equals $170002561/194288640>7/8$ in the old parameter. Dividing the total by $16dK$ proves (7). The intermediate polynomial part can of course be regarded as formal after changing source. The additional prime is imposed on specializations of the remaining simple factor. The fixed-source cap of $1/16$ has not been crossed.

[Exact checks](facts_r6.json) · [construction](scripts/facts_r6.py). The large polynomial is handled by composition. The original argument residues $6757658411856699501\bmod241^9$ and $18219439312976513829\bmod257^9$ have order exactly eight in $q(P)$ and are units in E. The last nonzero quotients are 204 and 74 modulo the respective primes. CRT restores the fixed progression since these primes avoid its original denominator. For a fully expanded small model the same routine takes $J=1+x^4$, computes its degree-32 corrected lift with constant three and exhibits the extra prime 17. The full degree-$170002560$ polynomial is specified by the recursion, not expanded by the checker.

### 1.7 PROVED-FULL · A simultaneous cutoff on specialization repeats

Let f be any fixed nonconstant squarefree integral polynomial, $0<a\le1/5$, and $X\le n<2X$ with $f(n)\ne0$. Define
$$
 R_{\le Z}(f(n))=\prod_{l^k\parallel f(n),\,l\le Z} l^{k-1},\qquad Z=X^{1-2a}.
$$
Except for $O_{f,a,\epsilon}(X^{1-a+\epsilon})$ arguments,
$$R_{\le Z}(f(n))<X^{2a}. \tag{8}$$
This counts the entire product, including unbounded valuations. For the reverse inequality, the product of $l^{\lfloor k/2\rfloor}$ at these primes is at least $X^a$. Multiply its individual prime factors up to first crossing $X^a$. One obtains $X^a\le D\le X^{1-a}$ with $D^2\mid f(n)$. The number of roots modulo $D^2$ is $O_{f,\epsilon}(D^\epsilon)$ by CRT and simple lifting outside finitely many primes. Even at each fixed bad l the counts are bounded independently of the exponent. A Bézout relation with the derivative bounds the derivative order at sufficiently deep roots by a fixed b. Two roots congruent modulo $l^{b+1}$ then differ by a multiple of $l^{k-b}$ modulo $l^k$ by Taylor expansion. Sum $O(D^\epsilon(X/D^2+1))$ over the indicated D. This proves (8).

Two applications make the scope explicit.

* Apply (8) to the squarefree product of the distinct primitive polynomial factors in the fixed-source remainder of [R5 (8)](ROUND5_REPORT.md#L130-L141) on a polynomial line, including the explicit J above. Collisions across factors cost at most constants from resultants. For the identity source take $f=(n^{16}+16)(n^{16}-16)$. Outside the counted set all primes up to Z together cost less than $X^{2a}$ on $L_c U_+U_-$. Thus a violation of the $r^{9/8}$ budget there requires a square of a prime above Z, and in fact the remaining weighted loss exceeds $X^{9/8-2a}$.
* For both prime starts take the squarefree product of the distinct factors of $C F_+F_-G_+G_-$, where $G_j=|A_j+8B_j|$. The **entire** C repeat can be included with the same exceptional exponent. A square of $l>Z$ in $(p-1)(p+1)(p^2+1)$ for large X can only lie in $p^2+1$, because $2(1-2a)>1$ and the factors meet only at 2. Write $p^2+1=s l^2$, $s\ll X^{4a}$. For each nonsquare s the positive solutions of the negative Pell equation up to this size are $O(\log X)$ uniformly. Quotients of two ordered positive solutions in $\mathbb Z[\sqrt s]$ have norm one, and when greater than one have integral half-trace at least two. Square s gives none. Hence this additional set costs $O(X^{4a}\log X)$, within the stated bound. In particular off $O(X^{1-a+\epsilon})$ arguments the total C and moderate F,G repeat is at most $O(X^{2a})$ on **both** starts.

This is a bound in the source variable, including on its subset of prime arguments. It gives no density estimate for the large squares. The fixed integer defining a progression and all polynomial degrees are fixed before the limit.

### 1.8 EXACT-COMPUTED · Order 11 without a filter and through 19 with one

[Oriented extension](scripts/ledger_r6.py) · [sieve and moments](scripts/euler_r6.cc) · [series](scripts/cusp_r6.py) · [certified endpoints](cusp_r6.json). The ledger through $X=1206000000$ contains **60741361 good primes**. SHA-256 of the ordered CSV is `97afcc3e052fe2738a5c4e873f5383e07998c941ff53a2045eb0e7e3fe2b9ce3`. The exact native bins have digest `6e2c9efbd3146e965f8cbc047ec715483d9a1c536de41c7368665b65010b2208`. The first channel uses $a(2)=1-\varphi$, the second its conjugate. The third is virtual. The original 86 million ledger is sealed, with a one-million overlap on regeneration, followed by disjoint ten-million determinant-chart shards. A separate segmented Eratosthenes enumeration checks every moving prime and omits 41959. Class assignments use the same oriented quintic formula as [R4](scripts/ray_r4.py), not a new proof of the lift.

For $h=0,2,4,6,8$ compute $v^{[h]}_n=[z^n] (1-2z)^hF(z)$ through 24. This is a **backward** difference with fixed polynomial multiplier, distinct from the moving forward window in (4). Its only possible zero as a multiplier is at $s=5/4$ where the Euler product converges. It changes no pole multiplicities. The following intervals are enlarged outwards.

|quantity|first|conjugate|virtual|
|---|---|---|---|
|$u_{11}$|$[-.12107,-.01406]$|$[-.52699,-.25779]$|$[.02432,.08792]$|
|$v^{[4]}_{17}$|$[-.22592,-.02836]$|$[-.99637,-.49428]$|$[.00759,.11938]$|
|$v^{[6]}_{19}$|$[-.28049,-.06434]$|$[-1.22080,-.59768]$|$[.01609,.12861]$|

For $h=0,4,6$ all signs are resolved through orders 11, 17, 19 respectively. Raw 12 is unresolved in all three. For $z_n=v^{[4]}_n$ the determinant $z_n z_{n+2}-z_{n+1}^2$ is **negative, negative, positive** in channel order at **both n=11 and 12**. The least absolute certified separation among these six exceeds $.000172$. This last comparison uses interval products of the separately enclosed entries. The sign contrast is finite, with no implication of a real pole or of late stabilization.

**Tail proof.** Work in $t=2-s$. Let J be the log Euler sum over $p^a\le X$ with determinant-one power traces divided by a, omitting P, and $J_\zeta$ its scalar zeta version including P. As $X<P^2$, only P itself needs to be restored to that version. With $U=\Gamma((3-t)/2)^2e^J$ and
$$ M(t)=X^{-t}\left(\exp(2(\log\zeta(2-t)-J_\zeta))-1\right),$$
the coefficients of $X^{-t}(L(2-t)e^{-J}-1)$ are bounded by those of M in absolute value. Expand the omitted logarithm and exponentiate. Each nonempty product has index $m>X$, absolute trace cost at most two per factor and Taylor weights $\log(m/X)^j/j!\ge0$ after translation. Here $7.5834\cdot10^{-11}<M_0<7.5835\cdot10^{-11}$. The error at n on the filtered series computed from $U-D(2-t)$ is at most
$$
 \sum_{k=0}^n M_k(3/2)^k
 \left|[z^{n-k}] (1-2z)^h (UX^t)_{t=3z/2}\right|.
$$
In particular the absolute value is taken **after** the known differences. The raw signed binomial identity is cross-checked at every positive order through 24.

The 400-bit ball calculation retains the [R5 uniform bulk and relative-bin proof](ROUND5_REPORT.md#L185-L196). Prime-linear terms use exact integer moments through degree 45 with $|p-H|/H\le1/16$ about each bin center H. Cauchy on radii $1/2$ in t and the relative offset costs $40H^{-3/2}8^{-46}(8/7)2^j$ per prime at order j. The 96-point quadrature on four unit panels on $[-4,0]$, real-node Bessel tail and infinite negative tail bound are uniform in j because $|x|^j/j!\le e^{|x|}$. Their combined absolute error per coefficient is below $10^{-38}$ before ball rounding. This includes the entire bulk and the infinite Euler error. No Fricke assumption is imposed in computing any channel.

### 1.9 EXACT-COMPUTED · Coverage

[Verifier](scripts/verify_r6.py) · [clean replay](replay_r6.txt). Run `python3 -B -O -u scripts/verify_r6.py --selftest` from a writable scratch copy of this lab with Python 3.12, python-flint 0.9.0, SymPy, NumPy, SciPy, GP with elldata and a C++17 compiler with GMP. Use two chart workers and cap numerical library threads. The optional `--rebuild` repeats the symbol, full pivot and native moment stages even with caches. Missing inputs are generated from the earlier frozen scripts. The ledger shards are resumable. To repeat the search itself run [the marked generator](scripts/marks_r6.py), which uses the saved search procedure, independently of the exact certificate replay.

The new prime extension, native moments, new sign orders, raw operator sums, cup products and three full pivot computations were run on the assigned worker. The integrated replay reused those intermediates and regenerated the exact marked LP faces from the supplied active sets, valuation fixtures, tensor test, 65 grids, bulk and signed intervals. **120/120 distinct mutations rejected**. These comprise 45 sign and pivot changes, six cup changes, 18 grid coordinates, ten matched/control endpoints, 15 specialization, finite-relation and tensor fields, and 26 analytic mutations. Some compare altered fields against deterministic regeneration. They are not 120 independent proofs. The checks include a synthetic repeated-pole Hankel rank and a finite relation at both zero and nonzero trace. They do not establish the unbounded analytic estimates, ordinary-prime theorem, general specialization argument or geometric transfers by computation.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 CONDITIONAL · Direct weighted price with one joint height

For each sign $j=0,1$ take the degree-eight frame and either cubic of degree 48. Use the [B01 and primal inputs](../../wave-20/astra63_breakthrough_blueprint_v1_review.md#L239-L277) and [depth-four price sheet](../../wave-20/astra63_w20_lane4_r2_exceptional_b_r8_depth4_and_48342cf_audit.md#L120-L151). Each integral frame consists of at most $N_i^{5/4+o(1)}$ labels of indices $\le N_i^{3/2+o(1)}$ and contains the target direction in its real image. Write
$$ x=\log_p(R(C)R(F)),\quad y=\log_p R(G),\quad R(n)=|n|/\operatorname{rad}(|n|). $$
Here is a sufficient condition requiring **no separate individual height bound**:
$$ \limsup_{p\to\infty}\log_p\left(\lim_{k\to\infty} H_k(p)^{1/k}\right)<(13-8j)/16. \tag{9}$$
In particular the common cut is $5/16$ in p-units. Both order and normalization matter. To see this let $q_i$ be the target evaluation of the primitive axis element in the actual image. It is a positive multiple of $m_{f_i}$ by B01. On a pure sign chart take the corresponding Walsh sum, including all its labels and its sign multiplicity in $q_i$. Evaluating an integral tensor lift gives $(q_8^3 q_{48})^k$. Taking absolute values using Deligne and label counts, then taking k-th roots, gives
$$
 m_{f_8}^3m_{f_{48}}\le q_8^3 q_{48}\le\max(1,t_8^3 t_{48})(N_8^3N_{48})^{2+o(1)}.
$$
By the primal periods and the adjoint norm comparison the height product $p^{72}$ is thus $\ll p^{o(1)}\max(1,t_8^3t_{48})N_8^3N_{48}$. Now $N_8^3N_{48}\ll p^{76-4x-y}$. Consequently $x+y/4\le1+\frac14\log_p\max(1,t_8^3t_{48})+o(1)$, and (9) suffices for a negative linear margin in the unrestricted minimum. This tests a single mixed integral price. Formula (5) exposes exactly the remaining real comparison. Substituting the target modular degrees themselves to assert the estimate would be circular.

**Second, localized sufficient route.** Under separate size exponents $\eta_i$ with $\tau_i=\eta_i/(1+\eta_i)$ the R5 criterion is $6\tau_8+12\tau_{48}<(13-8j)/64$. On the surviving set of (8) with no $l>X^{1-2a}$ squaring into F, $x\le2a+o(1)$. There **only** a degree-48 price is needed, with
$$12\tau_{48}+\tfrac32 a < (61-8j)/64 .$$
Indeed $x+y/4=3x/4+(x+y)/4$ and $x+y\le1+48\tau_{48}+o(1)$. The limiting allowable individual selector exponents as $a\downarrow0$ are $61/707$ and $53/715$, strict, each for sufficiently small fixed a. This is not a density-one assertion about large prime squares. **Promotion gate** for the complete route is an independent upper estimate in (9) on each marked family, using just one cubic per start. For the localized route one must additionally handle the omitted primes and the counted exceptions. The two $p=3$ selectors are for degree eight only.

### 2.2 PARTIAL · Remaining arithmetic and analytic gates

* **Specialization.** The sufficient mobile price on the positive family is $c^{9/128+o(1)}$. Equation (7) remains below $1/16$. Even on the density-one subset of (8) the missing estimate is the joint weighted large-prime cost after dividing by the actual small-prime cost. A pointwise conclusion also needs the exceptions. No control of that quotient is inferred from splitting in the fixed quartic norm field.
* **Spectra.** Equation (4) is exact but there is no certified late-block upper bound on either genuine input. A promotion gate is a subsequence with root rate zero at rank one, $\kappa=0$, for each genuine channel. The low virtual pole need not lie to the right of $333/400$. The improved (1) concerns poles in its stated range only. The finite determinant signs do not supply this gate. The ordinary-prime calculation and the transfer of the moving-angle proof to the virtual quotient need independent paper review.
* **Further conditional descent.** For a positive ordinary-prime population at an exponent $a>2/3$ on the same fixed-ratio blocks, the argument of §1.1 works for $\beta>1-(1+a)/10$. An ordinary population for every $a<1$ sufficiently close to one would give $\beta>4/5$. This requires the stronger prime theorem. The proof above uses only $a=27/40$.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH.** The polynomial CRT coordinates put the two degree-48 shadows in the same parameter before translation. It may be useful to study the two nearest integers jointly after removing the common $p\,\operatorname{rad}(CFGD)$, leaving the two distinct cube-end radicals. This suggests testing simultaneous resonances at large F repeats. No equidistribution or independence is asserted.

**HALF-PROOF.** The short-relation argument survives errors in (2) when the summed error is little-oh of $X^{\Re\gamma-k}$ at the first surviving moment. What is missing is any such accuracy after the cyclotomic interpolation. Real approximate row values do not carry the Galois argument used in §1.1.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**No new refutation of a standing claim.** Three limits of the attempts belong on record. The unmollified order-12 boxes still meet zero. The integral sign pivots give single-basis lifts much larger than the adaptive selectors even when the pivot index is one. The new specialization beats the earlier eighth-power charge by a strict but very small amount, within the known fixed-source bound. These are finite diagnostics or existing limitations. None disproves the targeted inequalities. Previously recorded controls remain in force, including the tilted complement, the oldform index, the medium-factor missing fiber and the distinction between actual virtual and genuine poles.

## 5. DO-NOT-REDO & KILL CRITERIA

* Do not restore a trace-density subtraction once actual finite row values have descended. If interpolation supplies only an abstract complex span without polynomially bounded integer counts, stop the short-relation inference.
* If proposed tensor savings depend only on rounding at fixed frames, compare to (5) first. A claimed stable price smaller than the real product fails cube duality.
* If a specialization merely increases formal ramification, subtract pole ramification and invoke the [fixed-source bound](ROUND5_REPORT.md#L130-L141). Track large primes in the remaining simple divisor separately.
* If a filter vanishes at a candidate pole, remove that candidate from the rate test or change the filter. If the Euler data lack the required global reflection, do not import the virtual escape argument. A prefix patch or a thin relabeling needs its own continuation proof.

**Next attack.** In the exact row descent, replace the single large predecessor factor by a proved full-rank criterion on actual prime samples that retains finite attained values. The short-relation finish only needs one sufficiently dense family. A generic product-of-factors argument already fails at the known missing fiber.

For the document seals, replace both report and inbox digest strings in this record by 64 zeros before hashing the full UTF-8 document. The verifier and the handback file digests use ordinary SHA-256.

```yaml
completion_record:
  proved: "One-sided escape above 333/400. Every fixed virtual signed Hankel rank has positive root rate. Stable mixed tensor height equals max(1,t8^3 t48). Both degree-eight starts at 3 have height one. For every fixed S, mobile exponent 277705471854721/4446073260195840 occurs infinitely often."
  open_assumptions: "Strict joint selector exponent below 5/16 in p, pointwise large prime squares and genuine late quiet blocks remain open."
  hunches: "Test joint nearest-period translations of the two polynomial Brox coordinates."
  refuted: "none"
  do_not_redo: "If descent loses bounded integer counts, stop the short-relation argument. Do not infer late signs from finite determinants."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — one prime population passes 5/6 and the tensor limit eliminates exponential rounding loss."
  audit_needed: "Review the unscaled chart, virtual moving-angle extension, confluent singular rates, sign normalization and simple-factor lift."
  next_attack: "Prove full rank on actual prime samples in a larger predecessor regime while preserving attained row values."
  deliverables_sha256:
    report: "attacks/persistent/astra63_phase2_unified_lab/ROUND6_REPORT.md 6fe9eda918570ea60ef9ba119f95b3fc873f5224b860133721db5b745069af3a"
    verifier: "attacks/persistent/astra63_phase2_unified_lab/scripts/verify_r6.py 2dae5f55499f67904e43953630366932a3da90ce986caa35898b521bcb0b2afa"
    inbox: "wiki/inbox/20261212-222040_astra63-phase2-lab_round6_cdc7.md 3b6d996277b25a2b6692a40d4b8755526736dfc4f9b3e6ff7bb4a1c930434e58"
```
