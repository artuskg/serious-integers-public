# Wave 20 · BIG5 turn 1 — independent replay and theorem audit

12 December 2026 · Stage B · baseline `8b9a159ff973161a82aa6d0a1151c9741f1c17de` · **Gate C: 0/6**. The checkout advanced during the audit; the source tree object and protocol/schema files were unchanged at the check. Nothing here is a formal proof or a claim to have run a proof assistant.

**Decision.** Retain B07. The unbounded quantity is a contour difference, not the value of a kernel at one pole. In fact, keeping the height damping and the real part in the estimate proves a stronger obstruction, separately at either end of the strip (§2.5). Retain the two companion cutoffs for the specified multiplier only. A new contour gives the possible completed degree-four quotient residue **below $7.71\,10^{-60}$**, still consistent with zero. Do not identify that quotient with the doublet. The main language correction is to B02: a leading Laurent coefficient is multiplied, not fixed.

## 1. Verdict register

Identifiers are those of the supplied register, not wiki theorem numbers. R = long report, S = short response, Z = certificate archive, G = guide (pins in §8). References to R use its line numbering; sections of internal notes identify the deciding auxiliary arguments. VERIFIED means checked as scoped below, using the named standard theorem inputs; QUALIFIED identifies a concrete restriction. The separate rejected inferences are not failures of the underlying computations.

|ID|Verdict|Deciding evidence and limit|
|---|---|---|
|B01|VERIFIED|R187–200; §3. Cyclic actuality and normalized fourth power are essential. Quaternionic parity rules out norm two, not genuine interior poles.|
|B02|QUALIFIED|R202–215; §3. Nonannihilation and the critical-line bound are correct. Literal coefficient equality and the same bound on the entire strip are false.|
|B03|VERIFIED|R143–183; §4. Totally real projective packet; two binary lifts for a fixed projective map with the specified finite ramification, then four conductor-$p$ doublets across the two embeddings.|
|B04|VERIFIED|R169–180; §4. Independent sextic construction, unconditional class upper bound plus matching quotients, finite-unramified cyclic quartic and local action.|
|B05|VERIFIED|R253–277; §5. All prime records and coefficient pairs rebuilt, two independent period enclosures with analytic tails; not an identity.|
|B06|VERIFIED|R279–323; §§2.1, 5. Plus Fricke defect, ordered signed polar sum, two remainders. No numerical horizontal bound.|
|B07|VERIFIED|R217–251; §2. Both scalar infinity types, arbitrary finite order at each pole, no separation. No automorphy input.|
|B08|VERIFIED|R325–336; §5. Matching local determinants and any finite prefix do not enforce the genuine functional equation.|
|B09|VERIFIED|R389–466; §6. Independent local rational functions, differential recurrence and exact norm polynomial; adjacent integers straddle unit combined uncompleted error.|
|B10|VERIFIED|R338–367; §7. Correct row counts and scaling. Genuine columns, not the two-column target-one minima. Ancillary replay differences in §8.|
|B11|VERIFIED|R360; §7. Direct entire numerator at the first zero and nonzero denominator derivative; no exact vanishing assertion.|
|B12|VERIFIED|R369–387; §7. Odd modularity calibration for 136/536, every integer $n\ge256$; no transfer to the real quintic.|
|B13|VERIFIED|R468–489; §7. Effective widths, possible translated frequencies, genuinely modular cuspidal input, correct bundle duality.|
|B14|VERIFIED|R183 and internal root-number note §6; §4. Self-dual untwisted signs only; spin six is entire and vanishes centrally.|

## 2. B07: from a pole to mass, without assuming automorphy

### 2.1 Which poles and which contours?

Fix a finite-image irreducible even doublet over $\mathbb Q$, or one fixed Dirichlet twist thereof. Use its primitive Artin factors, raw $L$, conductor $N$, and $a=0,1$ according as complex conjugation acts by $I,-I$. Suppose one twist has a pole. We use A. R. Booker, *Poles of Artin L-functions and the strong Artin conjecture*, Annals 158 (2003), 1089–1098, theorem on p.1090 and, essentially, **the proof**, (2)–(5), Lemmas 1–4 and (17)–(22). The bare theorem about infinitely many poles would not imply an amplitude estimate.

Nontrivial irreducibility excludes a trivial-character pole at 1, also after a character twist. Brauer induction, Hecke nonvanishing at the boundary and reflection put the completed poles in $0<\Re s<1$. At 0 use the completed functional equation; apparent gamma poles elsewhere on the left are removable in the product. Here completion relative to Booker's gamma factor changes it only by a nonzero constant and an exponential. Meromorphy implies isolated poles of finite individual order and finitely many in each compact rectangle. **No uniform** isolation, spacing, or bound on orders is available or needed. Finite Euler deletions do not cancel interior poles.

Here is the contour justification used also for B06. In a fixed finite Brauer product use primitive Hecke functions, collecting corrections explicitly if needed. By the Hadamard log derivative (A. Zaman, *Explicit estimates for the zeros of Hecke L-functions*, arXiv:1502.05679, Lemmas 2.2–2.3), at $2+it$ each zero with ordinate within one contributes at least $1/5$ in the real-part sum. The other contributions are nonnegative there; Euler and gamma log derivatives cost $O(\log(3+|t|))$. Count multiplicities. For both signs simultaneously delete intervals of radius $c/\log j$ about relevant ordinates from $[j,j+1]$. The union costs less than one for sufficiently small fixed $c$; finitely many local polynomials also have bounded counts per unit interval. At a remaining $T_j$, compare log derivatives horizontally with their values at 2. Nearby zeros cost $O(\log^2 T_j)$, distant zeros $O(\log T_j)$ by subtracting reciprocals and summing inverse-square distances. The gamma bound on a fixed enlarged strip follows by recurrence. Integration gives both function and reciprocal bounded by $\exp(O(\log^2 T_j))$ on these segments. This is not a bound at every height. For fixed $\delta>0$ the exponential decay left in Booker's integral kills the segments; the polar sum is first defined by **these rectangles**. No passage through the boundary integral at $\delta=0$ is required.

### 2.2 The boundary-growth input, including cancellation

Use $e(x)=\exp(2\pi i x)$ and $L_\alpha$ with coefficient phase $e(-n\alpha)$. A primitive character's finite Fourier inversion selects some rational $\alpha>0$ with an interior additive pole: the omitted Euler polynomials have no zero there. If $L$ itself is polar one may take **$\alpha=1$**. Rational additive twists are finite linear combinations of multiplicative twists times Dirichlet polynomials: split the prime-power valuations of the denominator, Fourier expand the unit part and recombine the remaining Euler tail. This establishes the strip and finite-order quotient properties on **both** sides, not modularity.

Set $x=2\sin(\delta/2)\asymp\delta$, and use the branch $\log\alpha+i(\pi/2-\delta)$. Write $S_\delta$ for the right-minus-left integral of $Lh_\delta$ divided by $2\pi i$, where
\[
h_\delta(s)=\pi^{-s}\Gamma((s+a)/2)^2(s-1/2)^{2-a}\exp((1/2-s)(\log\alpha+i(\pi/2-\delta))).
\]
Reflection converts the left edge to the dual right edge with scalar $W(-1)^{2-a}$ and reciprocal argument. Booker's shifted gamma expansion through $k=-1$ has terms $b_k(2\pi)^{-s}\Gamma(s+k-1/2)$. Its error on $\Re s=3/2+\Delta$, $0<\Delta<1/2$, is integrable uniformly, $O((1+|t|)^{-3/2+\Delta})$ at infinity. The $k=-1$ term after additive inversion can move to $1<\sigma<3/2$; the gamma residue at $3/2$ costs $O(1)$. The other terms use $x^{-s-k+1/2}$ and opposite phases $\pm(\delta(s-k-1/2)/2+\pi k/2)$, directly by Mellin inversion of the exponential (Booker (9), (19)).

Put $A=\alpha^{1/2-s}L_\alpha(s)$, $B=W(-1)^a(1/(N\alpha))^{1/2-s}L^\vee_{-1/(N\alpha)}(s)$. The leading bracket at $k=2$ is $f_0=-(A-B)$. Two cases exhaust the argument.

* If **any** pole of $f_0$ remains, say real part $u>0$, the leading inverse Mellin term is not $O(\delta^{-3/2-u+\epsilon})$ for any $\epsilon>0$. Otherwise the forward Mellin integral would be holomorphic at that pole (rapid decay at infinity follows by moving right). This argument uses a singularity, not a simple residue or a rightmost pole. After removing the leading bracket, its remainder carries a factor $\delta$; it and lower $k$ cost $O_\epsilon(\delta^{-3/2-\epsilon})$ on a line just right of 1. Choose $2\epsilon<u$. Cancellation at one particular pole alone does not put us in the next case.
* If $f_0$ is entire, write $B=A+f_0$. The $f_0$ terms are bounded after shifting left across the explicit gamma poles. To justify this application of Phragmén–Lindelöf, the entire quotient has finite order (cancel common canonical factors, or use the characteristic of a quotient); outside the strip the finite twist expansion, Euler bound and reflected gamma ratios give polynomial growth. The only gamma residues encountered after moving sufficiently far left have nonnegative powers of $x$. The remaining sine expression, after factoring out $x^{-s-3/2}$, has zero constant term. After removing the common $2i A$, the coefficient of $\delta$ is
\[
 (2\pi)^{-s}\Gamma(s+1/2)
 [b_1-\tfrac12 b_2(s+1/2)(s-5/2)]
 =-\tfrac12 b_2(2\pi)^{-s}\Gamma(s+1/2)(s-1)^2.
\]
Indeed duplication and $\Gamma(z+u)/\Gamma(z+v)=z^{u-v}(1+(u-v)(u+v-1)/(2z)+O(z^{-2}))$ give $b_2=2^{-a}\sqrt{8\pi}$ and $b_1/b_2=-9/8$: the ratio correction is $+1/4$ or $-1/4$ in units of $1/s$, the polynomial contributes $-1$ or $-1/2$, and division by $\Gamma(s+3/2)/\Gamma(s)$ contributes $-3/8$. This coefficient preserves **every order** of an interior pole of $A$. Taylor remainders are integrable on $1+\epsilon$ by residual gamma decay, costing $O_\epsilon(\delta^{-1/2-\epsilon})$. The Mellin argument now excludes $S_\delta=O(\delta^{-1/2-u+\epsilon})$ for each such real part $u$ and sufficiently small $\epsilon>0$.

This proves unboundedness along an approach to zero, **not** a monotone blow-up, not growth at every rational angle, and not growth of $h_\delta(\rho)$ at fixed $\rho$. The latter has a finite limit. In particular a simple central pole can be killed outright by this kernel. The argument survives that example because it is a statement about the whole transform. Retwisting gives the result for each twist separately, not for an inequivalent doublet absent a twisting relation.

### 2.3 Uniform estimate and summed principal parts

Write $\rho=\beta+it$, $X=1+|t|$, $B_X=\max(4,\log X)$ and $J_\rho=\sum_{k=1}^{m_\rho}B_X^{k-1}|[ (s-\rho)^{-k}]L|$. For $|t|\ge2$ and $|s-\rho|\le r\le1/4$, $s=\sigma+i\tau$ lies in $[-1/4,5/4]$ in real part with $|\tau|\ge7/4$. Both possible gamma functions are analytic there. Uniform Stirling with a compact remainder costs $O(X^{\sigma+a-1}e^{-\pi|\tau|/2})$ for the square. The polynomial costs $O(X^{2-a})$, and $\pi^{-\sigma}\alpha^{1/2-\sigma}$ is bounded by a constant depending only on $\alpha$. The remaining phase gives $e^{-\delta\tau}$ for positive height and $e^{-(\pi-\delta)|\tau|}$ for negative height. Replacing $\tau$ by $t$ costs at most $e^{\pi/4}$. Thus, with one enlarged $C_\alpha$, the disk bound is $C_\alpha X^{1+\beta+r}e^{-\delta|t|}$, $0\le\delta\le\pi/4$.

Take $r=1/B_X$, so $X^r\le e$. Apply Cauchy to **the kernel only**:
\[
 |h_\delta^{(k-1)}(\rho)|/(k-1)!\le eC_\alpha X^{1+\beta}e^{-\delta|t|}B_X^{k-1}.
\]
The derivative inequality uses this **chosen** radius, not $r^{1-k}\le B_X^{k-1}$ for arbitrarily smaller radii. No constant depends on $k,m_\rho$, or the distances to adjacent poles or strip edges. Multiplication of local Laurent series gives the residue bounded by $eC_\alpha X^{1+\beta}e^{-\delta|t|}J_\rho$. If $\sum X^2J_\rho$ converged, uniform absolute convergence of the high-pole sum and continuity of the finitely many low terms would bound $S_\delta$ by §2.1, contradicting §2.2. This proves the first assertion for raw coefficients.

### 2.4 Stieltjes step

Let $D(T)$ count **distinct locations** with $2\le|t|\le T$. Each costs at least one in the pole count with multiplicities, bounded by the fixed Brauer denominator zero counts including their powers. Thus $D(T)\ll T\log(3+T)$ by §2.1. One $J_\rho$ already includes every order at its location. A finite proposed limsup would imply eventual domination of $X^2J_\rho$ by a constant times $w(|t|)=1/((1+|t|)\log^{2+\epsilon}(3+|t|))$. In $\int w\,dD$ the upper endpoint $w(T)D(T)$ tends to zero and $\int D(-w')$ converges by comparison with $\int^\infty dt/(t\log^{1+\epsilon}t)$. Equal heights cause jumps, not an error. Therefore **$\limsup X^3\log^{2+\epsilon}(3+|t|)J_\rho=\infty$ for every $\epsilon>0$**. The logarithmic endpoint does not follow from this counting argument alone.

### 2.5 Sharpening from the same proof

[derived] For each such fixed $L$ put $b=\sup_{\rho}\Re\rho\le1$ (nonempty by Booker's theorem). For **each sign** and every $\eta>0$,
\[
 \sum_{\pm t\ge2} X^{\beta+1/2-b+\eta}J_\rho=\infty,
 \qquad \limsup_{\pm t\to\infty}X^{3/2+\eta}J_\rho=\infty.
\]
Indeed choose $\alpha=1$. The **negative** high half of the grouped sum is uniformly bounded by closing that half alone: take a fixed regular negative horizontal edge, vertical rays on the two outer lines and the lower admissible edges. Decay there is at least $e^{-3\pi|t|/4}$ before polynomial factors. This does not require absolute convergence of individual residues on that half. Low terms remain bounded. Suppose the positive sum displayed above were finite; decrease $\eta$ if necessary so $0<\eta< b$. By §2.3 its contribution is $O(\delta^{-(b+1/2-\eta)})$, since $\sup_{X\ge1}X^{b+1/2-\eta}e^{-\delta(X-1)}$ has that order. This is inconsistent with the first case of §2.2 since $b\le1$. In the second case $L_1=L$; choose an actual pole with real part $u>b-\eta/2$ and then sufficiently small $\epsilon$. The second growth estimate is again incompatible. Conjugating the representation reflects ordinates and preserves $b$ and the absolute principal coefficients, giving the other sign. As $\beta\le b$, even $\sum X^{1/2+\eta}J_\rho$ diverges on either side. Apply §2.4 with $\eta/2$ in that weaker mass bound to exclude $J_\rho=O(X^{-3/2-\eta})$. No assumption that the supremum is attained, and no lower bound on the density or on a specific residue, enters this improvement.

## 3. B01–B02: what is separated, what is preserved

For an integral virtual character of degree two actual on each cyclic subgroup, normalize on the abstract cover $(g,z)$ with $z^2=\det(g)$ by twisting by $z^{-1}$. Then $x$ is real, $x(g^2)=x(g)^2-2$, and the fourth symmetric character is $x^4-3x^2+1$. It descends as the original fourth power tensored by inverse determinant squared. This maneuver neither assumes a global Galois square root nor deduces regularity of an unnormalized fourth power. At 1, order equals minus trivial multiplicity by Brauer induction. Write $A=E x^2\in\mathbb Z_{>0}$ and $t=E(x^4-3x^2+1)\le0$. The symmetric square has dimension three, norm squared $t+A$, and trivial multiplicity $A-1$. Thus $(A-1)^2\le A$, giving 1 or 2. In case 1 positivity of dimension fixes the sign of the single constituent, and $0<t+1\le1$ gives an actual irreducible symmetric square.

In case 2, $b=\psi^2x=x^2-2$ has degree two, norm squared $t+1$ and indicator $t-1$. Thus $t=0$ and $b$ would be a single quaternionic constituent. For a self-dual irreducible, an equivariant antilinear $J$ squares to $\pm1$; on both symmetric and alternating squares $J\otimes J$ squares to $+1$. Their difference is the second Adams operation. Nonselfdual pairs are realifications, so their Adams images also come from the real ring. This holds under integral subtraction, and all quaternionic multiplicities in that image are even. Contradiction. Actuality descends by untwisting and factoring out the kernel. The virtual biquadratic controls have scalar signs and fourth character constantly five. Conversely a genuine doublet with reducible adjoint has a stable line of traceless endomorphisms; a nilpotent gives an invariant line, a semisimple one an invariant pair of eigenlines. In the irreducible case this is dihedral induction and does not supply a polar counterexample. The criterion is **not** a theorem that all genuine doublets are holomorphic.

Averaging the $q-1$ nonzero additive shifts multiplies coefficients by $1$ on multiples of $q$ and $-1/(q-1)$ otherwise. At a good scalar prime set $y=\varepsilon q^{-s}$. Removing the local series therefore gives $M=1-q(1-y)^2/(q-1)$. In the open strip $\Re(M/y)\ge(2q-q^\sigma-q^{1-\sigma})/(q-1)>1$ by strict convexity. Hence $|M|\ge1/q$ on the closed strip and $|M|\ge2/(\sqrt q+1)$ at its center line. The latter is sharp there; at $q=2,\varepsilon=1,2^{-s}=9/16$ it fails off that line. The new top coefficient is **$M(\rho)c_{-m}$**, not $c_{-m}$ in general, and derivatives mix lower coefficients. This is also the precise rule in the archive's A1/A2 note, §A2. No arbitrary high-order residue is protected. The projectively split Chebotarev density is $1/60$ for projective image $A_5$.

## 4. B03, B04, B14: the arithmetic chain

[computed + derived] Set $p=41959$. The [field checks](../checks/astra63_w20_audit_w20_big5_turn1_check.py#L96-L157) and [binary action](../checks/astra63_w20_audit_w20_big5_turn1_check.py#L590-L638) do not call a delivered module. The quintic with ascending coefficients $(3,13,-15,-18,-1,1)$ has five real roots, discriminant $p^2$, index one, types 5 and $(1,1,3)$ at 2 and 3. A transitive subgroup of $A_5$ with those types is $A_5$ (no order 15 or 30 subgroup). There is just the one tame cubic branch and two rational branches at $p$; $p\equiv1\pmod3$ forces decomposition into the centralizer of the inertia generator, hence $D=I=C_3$.

For an independent resolvent, take the difference between sums of edge products on a pentagon of roots and on its complement, then square. The six complementary pairs form a transitive orbit; the stabilizer in $S_5$ has size 20, with even half $D_{10}$. Symmetry and integrality let us recover coefficients by single-integer Arb isolation. The monic sextic in descending order after its leading term has coefficients
`-2224, 1613344, -413640064, 29532531968, -792697682944, 7186517069824`.
It is irreducible and exactly isomorphic to the proposed sextic with ascending coefficients $(41887,-p,11775,0,-278,0,1)$, of index 6151, field discriminant $p^4$, six real places and two $(e,f)=(3,1)$ completions at $p$.

On classes $1,2,3,5_a,5_b$, induction of a nontrivial cubic character of $A_4$ gives $(5,1,-1,0,0)$, while the sign of $D_{10}$ gives $(6,-2,0,1,1)$. Indeed average over the stabilizer intersection with each class, weighted by centralizer size divided by stabilizer order. Thus $T=5$, $P=3_a+3_b$ have one and two inertia invariants, exponent four each. Dividing by the inducing field discriminants gives character conductor norms $p^2,1$, respectively. Their archimedean multiplicities are five and six real even factors. The monomial descriptions prove entirety but do not save conductor. The degree-four quintic quotient and the spin six are different objects.

**Existence and ordinary class group.** The binary central embedding obstruction vanishes locally: choose an unramified lift of Frobenius away from $p$, the order-three section over $D_p$ at $p$, and the trivial section at infinity. The local-global injection on the two-torsion Brauer group gives a lift. Its auxiliary scalar inertia characters are restrictions of local quadratic characters (compare with those unramified lifts). Patch the finitely many unit characters by a quadratic Dirichlet character, including the full 2-part via the units modulo 8. The remaining difference characters unramified outside $p$ are $1,\chi_{-p}$; interchange them to select $C_3$, not $C_6$, inertia. Each lift has determinant one and no invariants there, hence conductor $p^2$. The nonsplit binary cover has no complement, so the image is the full binary group.

The PARI class computation returned cyclic invariants $[6]$ and `bnfcertify(K,1)=1`. **Only a quotient bound** is used (PARI/GP reference, `bnfcertify`, flag 1). The fixed field of the rotations in $D_{10}$ gives an ordinary unramified quadratic extension: inertia intersects the stabilizer trivially and the field is real. For the cubic lower quotient, shift by $-4302$; for the shifted polynomial $J$, $-J(0)/(p[J]_3)\equiv36258\equiv16357^3\pmod p$, with the linear and quadratic coefficients divisible by $p$. A uniformizer $u$ in the cubic branch has $u^3/p$ a unit with this residue, hence a cube by Hensel. This is the cyclotomic cubic completion: $p$ is a norm from the cyclotomic extension (norm of $1-\zeta_p$), and the tame cubic norm subgroup is generated by $p$ and cube units, as for $\sqrt[3]p$. The two sextic completions are that same cubic; base change kills the ramification. The cyclotomic cubic is real and disjoint from the simple nonabelian closure. These two quotients force $C_6$ unconditionally.

**Narrow group and quartic.** Exact integral characteristic polynomials and norms for five units, and real-place signs with $-1$, give binary rank five. This bounds the narrow kernel by two, without assuming these generate all units. The preimage of $D_{10}$ modulo its normal $C_5$ is $C_4$ (a lifted reflection squares to the center); its extension is finite-unramified, so the narrow class group has a cyclic quotient of order four. Its order is therefore 12 and its 2-part is cyclic. The all-real ray computation agrees; it is not the proof. No such quotient exists in the ordinary group. Central complex conjugation must consequently be $-I$ for the $C_3$ lift; scalar conjugation remains determinant-even, not odd.

The exact relative quartic witness $Z^4+aZ^2+b$ is read as authenticated polynomial data, not generated by the class calculation. It has a single irreducible degree-four factor and unit relative discriminant. Independently set $d=a^2-4b$: $d$ is nonsquare but $bd$ square. In $K_6(\sqrt d)$ choose $w^2=b$ with $\bar w=-w$; sending $Z$ to $w/Z$ switches the two quadratic roots for $Z^2$ and squares to $-Z$. This proves cyclicity rather than just normality. The resultant down to the rationals is isomorphic to the degree-24 trace model; its discriminant is $p^{16}$, with no real embeddings and exactly four primes $(3,2)$ at $p$. Uniqueness of the narrow quartic identifies it with the binary construction; the core of $C_5$ is trivial. This connects the polynomial to the representation, a step a matching discriminant alone could not supply.

**Twists and signs.** The cubic match makes the local representation $\eta(\theta\oplus\theta^{-1})$, $\theta(p)=1$ tame cubic. The residue degree two in the coset field forces the unramified central sign $\eta(p)=-1$: inertia has order three, the decomposition image has order six and the cubic extension has no unramified phase. The two primitive cubic twists, defined by $6\mapsto\zeta_3^{\pm1}$ (6 generates), each leave one invariant line with Frobenius $-1$, hence conductor $p$, local factor $(1+p^{-s})^{-1}$ and the respective squared twist determinants. Two inequivalent binary embeddings give four packets. Cubic characters are even; the archimedean shift here is 1 twice.

In symmetric powers $1,3,5$ the exponents $j,j-2,\ldots,-j$ modulo 3 give multiplicities $(0,1,1),(2,1,1),(2,2,2)$ in order $1,\theta,\bar\theta$. Paired tame normalized Gauss sums multiply to $\theta(-1)=1$; the quadratic factor contributes an even number of minus signs. Infinity contributes $i^2,i^4,i^6$, giving **$-1,+1,-1$**, unchanged for the other doublet. To check spin-six entirety, its trace $x^5-4x^3+3x$ is $6,-6$ on the two central elements, zero at orders 3,4,6 and $1,-1$ at orders 5,10. Its squared norm is $(72+48)/120=1$. Restrict to the order-20 stabilizer and pair with a faithful character of its $C_4$ quotient: $(6+6+4+4)/20=1$. Equal dimensions give induction, hence Hecke entirety. The self-dual sign forces the spin-six central zero. It neither forces a holomorphic doublet nor gives the conductor-$p$ twists a scalar sign.

## 5. B05, B06, B08: from traces to a signed constraint

[computed] Every prime, not just a sample: [independent reconstruction](../checks/astra63_w20_audit_w20_big5_turn1_check.py#L160-L284) uses PARI degree factorizations, maximal-order decomposition at $2,3,41,43,47,479,1297,6521,41959,162671$, and the binary action on the 24 nonzero vectors of $\mathbb F_5^2$. For orders $1,2,3,4,6$ the traces are $2,-2,-1,0,1$. For order 5 take $-\phi$ or $\phi-1$, $\phi=(1+\sqrt5)/2$; order 10 negates the corresponding trace. Squaring swaps the two five-cycle classes. The global discriminant orientation is recovered by **minus the norm** of $(\sigma x-x)(\sigma^2x-x)$: the cyclic products have three wraparound sign reversals. At 2 exhaustive lifts modulo 4 of $x^2$ give only $x^2+2x+2$ as a root, and oriented discriminant 1 modulo 4, i.e. $-p$. This prevents independent choices of signs by prime.

Largest-prime recursion $b_n=b_\ell b_{n/\ell}-[\ell^2\mid n,\ell\ne p]b_{n/\ell^2}$ in $\mathbb Z[\phi]$ uses $b_p=-1$ for the **twisted** invariant factor. Restore the cubic phase on the prime-to-$p$ part. All 148,933 records match SHA-256 `beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b`; all 2,000,000 pairs match `efe3235f1a0564f94728769bdf61da8c2047c7819ef37767a3fb0260be3fdfe7` including the format's unused index zero, first basis array then second, little-endian signed 32-bit. Both were compared bytewise too.

With $z=(1+2i)/p$, $U z=z/(1-pz)=(-2+i)/(2p)$, so the odd-reflection Fourier series gives the difference with factor $2i/\sqrt{2p}$ and weight $\sin(2\pi n/p)[K_0(\pi n/p)+2K_0(4\pi n/p)]$. Multiples of $p$ give zero. The independent sum reuses the $k=4n$ Bessel values but **not** the supplied Tricomi implementation. For $K_0(x(1+t))$ the differential equation is $(1+t)f''+f'-x^2(1+t)f=0$. Use a degree-89 Taylor polynomial seeded by $K_0(x),-xK_1(x)$, $|t|\le1/32$; the integral representation bounds its circle at $1/2$ by $K_0(x/2)$, so the error is at most $K_0(x/2)16^{-90}(16/15)$. The 576-bit blocks also meet direct endpoint evaluations. From $|a_n|\le d_2(n)\le2\sqrt n$ and $K_0(v)\le e^{-v}\sqrt{\pi/(2v)}$ each frequency tail costs at most $2e^{-w(m+1)}/(1-e^{-w})$. For $(w,m)=(\pi/p,2000000),(4\pi/p,620000)$ the sum of bounds is below $2.471161136711\,10^{-61}$. Independent partial moduli are below $2.48427\,10^{-67},6.01173\,10^{-67}$. The resulting upper bounds are below $2.471164\,10^{-61},2.471168\,10^{-61}$; conjugation preserves moduli. Both admit zero. The fresh guided run instead used all 1,107,447 contributing indices for both frequencies.

**Mellin and signs.** For $z=y(w+i)$ let $E_w=i\pi w\,{}_2F_1((s+1)/2,(s+1)/2;3/2;-w^2)$ and $B_z(s)=\sqrt y E_w(s)(\sqrt N y)^{-s}$. Integrate the odd exponential difference against $K_0(2\pi ny)y^{s-1}dy$: expansion for $|w|<1$ and $\int K_0(v)v^{u-1}dv=2^{u-2}\Gamma(u/2)^2$ give $n^{-s}\Gamma_{\mathbb R}(s+1)^2 E_w$; continue along the real axis via the integral. At 2 the transform at $n=1$ is $iw/(4\pi(1+w^2)^{3/2})$. Absolute inversion on line 2 gives $u(z)$ using $\Lambda=N^{s/2}\Gamma_{\mathbb R}(s+1)^2L$ and $B_z$. Fricke sends $(y,w)$ to $(1/(Ny(1+w^2)),-w)$. Euler transformation gives $B_{H_N z}(1-s)=-B_z(s)$; thus right minus left equals **$u(z)+Wu^\vee(H_N z)$**, not a minus. Since $H_N U=T H_N$, the dual terms disappear on taking the difference. Substitution yields
\[
 K_N=B_z-B_{Uz}=\frac{i\pi}{\sqrt{2N}}\{(\sqrt N/2)^s h_{1/2}(s)+2(2\sqrt N)^s h_2(s)\},\quad h_w=E_w/(i\pi w).
\]
With $F=\Lambda K_N$, the counterclockwise rectangle gives
\[
 D=\sum_{|\Im\rho|<T}\operatorname{Res}_\rho F+\frac1{2\pi i}\int_{-1}^2(F(\sigma+iT)-F(\sigma-iT))\,d\sigma+V_T.
\]
The horizontal term costs $3M_T/\pi$ for a boundary maximum $M_T$; no numerical $M_T$ was established. Rotate $v$ by $\operatorname{sgn}(\Im s)\theta$, $\theta=\arctan(1/4)$. Bound the Bessel integral by $K_0(v\cos\theta)$ and the sine difference by $2e^{|w|v\sin\theta}$. Integrating $v$ first gives $c_w=[2\pi^2(\cos\theta-|w|\sin\theta)^2]^{-1}$ using $\int_0^\infty\operatorname{sech}^2 t\,dt=1$. Thus $c_{1/2}=34/(49\pi^2), c_2=17/(8\pi^2)$. On the dual side both heights are $2/5$. The [independent bounds](../checks/astra63_w20_audit_w20_big5_turn1_check.py#L639-L659) use
\[
 C_N=\frac{\zeta(2)^2}{\pi\theta}\sum_{(y,w)=(2/N,1/2),(1/(2N),-2)}c_w(y^{-3/2}+(2/5)^{-3/2}).
\]
$C_p<19152917$; $C_p e^{-\theta T}$ is below $6.415313\,10^{-68}$ at 700 and $7.750922\,10^{-100}$ at 1000. The rotation extends to the right half of the horizontal strip using the extra factor $O(v)$ at zero; use reflection on the left. Section 2.1 then kills both horizontal integrals along the admissible sequence. Hence $D=\lim_j\sum_{|\Im\rho|<T_j}\operatorname{Res}_\rho F$. These are **completed** principal parts paired with all kernel derivatives, grouped and signed; not an absolute sum, individual upper bound or a bound for the raw $J_\rho$.

**Passing decoy.** With $X=\ell^{-s}$ at a good prime, $(1-\omega^2X^2)/(1-\omega X^4)=1/(1+\omega^2X^2)$ since $\omega^4=\omega$. The two eigenvalues $\pm i\omega$ have the correct determinant. Supply $(1+p^{-s})^{-1}$ separately. In $L(4s,\omega)/L(2s,\omega^2)$ take a nontrivial denominator zero $\rho$ with $\Re\rho\ge1/2$ (infinitely many zeros and symmetry about the line). At $\rho/2$, $L(2\rho,\omega)\ne0$ by nonvanishing through the line 1. Replacing good factors through two million by the genuine ones multiplies by functions nonzero and regular in the open right half-plane. The pole survives, but coefficients through that prefix and the same divisor majorant give the identical certificate. This product cannot have the genuine reflection: its interior poles lie strictly left of the center, while the candidate dual is regular on the reflected side. This rejects the finite-period test alone, not the genuine functional equation.

## 6. B09: two reflected tails in uncompleted units

[derived + computed] The following is a reconstruction, not another optimization. Only the proposed rational polynomial coefficients and comparison intervals are read from the authenticated witness. No supplied solver, moment routine, matrix or prime list is used.

### 6.1 Local identities for every power

Put $u=x^2$ and $A_d(x)=\sum_{j=0}^{d-1}\binom{d-1}j^2x^j$. The inverse Euler denominators $D$ (local series $1/D$) and coefficientwise squares $S$ are:

|type|$D_T$|$D_P$|$S_T$|$S_P$|
|---|---|---|---|---|
|identity|$(1-x)^5$|$(1-x)^6$|$A_5/(1-x)^9$|$A_6/(1-x)^{11}$|
|22|$(1-x)(1-u)^2$|$(1+x)^2(1-u)^2$|$(1+x)(1+4u+u^2)/(1-u)^5$|$(1+18u+42u^2+18u^3+u^4+x(4+36u+36u^2+4u^3))/(1-u)^7$|
|3|$(1-x)(1+x+x^2)^2$|$(1-x^3)^2$|$(1+x)(1+x^3)/(1-x^3)^3$|$(1+x^3)/(1-x^3)^3$|
|5, either|$1-x^5$|$(1-x)(1-x^5)$|$1/(1-x^5)$|$(1+x+x^2+x^3+x^4)(1+x^5)/(1-x^5)^3$|
|$p$|$1-x$|$(1-x)^2$|$1/(1-x)$|$(1+x)/(1-x)^3$|

These local polynomials follow by eigenvalue Fourier inversion of the class traces in §4, using trivial decomposition action on the inertia invariants at $p$. For the sextic permutation series the only difference from $P$ is $x\mapsto-x$ at type 22: its two fixed letters carry minus signs and both length-two orbits retain positive norm signs. Thus $a_n(P)=\lambda(n)r_{K_6}(n)$ with $\lambda$ completely multiplicative, with $\lambda(\ell)=-1$ exactly at type 22 and $+1$ at all other primes. There is no same-norm cancellation.

[Exact verification](../checks/astra63_w20_audit_w20_big5_turn1_check.py#L287-L334): for cycle order $m$ (1 at $p$), let $h$ be the maximum root multiplicity and write $A=(1-x^m)^h/D$. For $0\le i<m$, the coefficient at $mj+i$ is $\sum_{l=0}^{h-1} A_{ml+i}\binom{j-l+h-1}{h-1}$. This polynomial holds even at $j<l$, where the corresponding term vanishes. Squaring gives degree at most $2h-2$ in $j$. Thus multiplication by $(1-x^m)^{2h-1}$ annihilates all coefficients from index $m(2h-1)$ on, making the exact finite numerator comparison conclusive. This establishes each rational function for every prime power.

The squared divisor ratios are dominated since $(k+1)(k+d^2)-(k+d)^2=k(d-1)^2\ge0$ with initial equality. Therefore the infinite second mass at $\sigma=2B-1>1$ is at most
\[
 M_2=\zeta(\sigma)^{d^2}\prod_{\ell\le10^6}(1-\ell^{-\sigma})^{d^2}S_{d,\ell}(\ell^{-\sigma}).
\]
All 78,498 types were independently rebuilt by full quintic factor degrees with the explicit ramified branch. Cauchy–Schwarz leaves $\sum_{n>N}n^{-1-2(r-B)}\le N^{-2(r-B)}/(2(r-B))$, without shifting $N$ by one. Use its square root times $\sqrt{M_2}$.

### 6.2 Weighted Barnes and exact degree 96

For $a=r/2$, the Fourier transform with phase $e^{ivx}$ of $(2\cosh(x/2))^{-2a}$ is $|\Gamma(a+iv)|^2/\Gamma(2a)$ by $u=e^x$. Translate the integration path by $2i\theta$ in its zero-free strip ($|\theta|<\pi/2$); Plancherel squares the factor $e^{2\theta v}$. At zero tilt the beta integral gives $\int|\Gamma(r/2+iv)|^4dv/(2\pi)=\Gamma(r)^4/\Gamma(2r)$. At tilt, divide by this result. The ratio integrates $(1-z\operatorname{sech}^2(x/2))^{-r}$ against the normalized $(2\cosh(x/2))^{-2r}dx$, $z=\sin^2\theta$. The $j$-th power of the squared sech has mean $(r)_j/(r+1/2)_j$ by a second beta integral. Hence $H={}_2F_1(r,r;r+1/2;z)$. All differentiations on compact subintervals are justified by exponential decay. Normalized moments are $H^{(k)}/(4^k H)$, not $H^{(k)}/H$.

The [independent norm](../checks/astra63_w20_audit_w20_big5_turn1_check.py#L336-L424) uses only two scalar hypergeometric seeds: $H$ and $H'=\sin(2\theta)r^2{}_2F_1(r+1,r+1;r+3/2;z)/(r+1/2)$. The Gauss equation gives
\[
 \sin(2\theta)(H''-4r^2 H)+4r\cos(2\theta)H'=0.
\]
Both tilts are interior and nonzero. Taylor coefficient comparison recovers derivatives through 192. With $c=r-1/2$, form the **rational polynomial** $A(u)=Q((1+u)^2)$ of degree 96, multiply $A(u)A(-u)$, verify exact evenness, and substitute $u^2=-4v^2/c^2$. Its even coefficients contract with the moments above. This computes a genuine nonnegative norm without a Gram solve. Verify $Q(-t^2/c^2)\ne0$ independently for $t=\Im\rho_1$. The means of the squared moduli are in $0.02011408835410\pm10^{-14}$ and $0.02637002313306\pm10^{-14}$, respectively. The resulting factors $C=\cos^{2r}\theta\,H\sqrt{E_\theta|A(2iv/c)|^2}/|Q(-t^2/c^2)|$ are in $0.115500015451920564\pm10^{-18}$ and $0.130521086167257764\pm10^{-18}$.

### 6.3 Absolute normalization and sign tests

Use the full multiplier $e^{-id\theta(w-1/2)/2}Q(((w-1/2)/c)^2)/Q(-t^2/c^2)$ with $\theta=\arctan(t/r)$. Entire completed companions justify moving the contour. Dividing at $\rho_1$ costs $e^{-d\theta t/2}/(q^{1/2}|\Gamma_{\mathbb R}(\rho_1)|^d)$ with $q=p^2$; the reflected tilt changes sign, not this normalization. Write $\Im w=2v$; both denominators have modulus at least $c$. On $d-4$ gamma factors Euler contour rotation gives $e^{\theta v}|\Gamma(r/2+iv)|\le\Gamma(r/2)\sec^{r/2}\theta$. The other four use the tilted integral and Cauchy–Schwarz for the multiplier. Conjugation makes the second absolute bound identical. Thus, assembled without logarithmic optimization,
\[
 E(N)=\frac{4}{c}\left(\frac q{\pi^{d/2}}\right)^c
 \frac{e^{-d\theta t/2}}{|\Gamma(\rho_1/2)|^d}
 (\Gamma(r/2)\sec^{r/2}\theta)^{d-4}
 \frac{\Gamma(r)^4}{\Gamma(2r)}C\sec^{2r}\theta\,
 N^{B-r}\sqrt{\frac{M_2}{2(r-B)}}.
\]
The 4 is **two tails times Jacobian two**. No omitted completion, angle or one-sided error. The main sums must use these same weights.

|packet; $(B,r)$|$M_2$ rounded|inclusive $N$ per sum|outward $\log E(N)$|outward $\log E(N-1)$|
|---|---:|---:|---:|---:|
|T; (1.0764115817, 19.5843717851)|8.41642293351901|36,113,150,381|$[-8.687322,-8.687321]10^{-11}$|$[4.256259,4.256260]10^{-10}$|
|P; (1.0893759262, 18.8435975487)|22.4690994659339|63,708,906,096|$[-1.362257,-1.362256]10^{-10}$|$[1.424515,1.424516]10^{-10}$|

At 2048 bits both pairs overlap the stored signed balls, with internal radii below $10^{-535}$ before display rounding. Since $r>B$, these are the first integers passing **this majorant with this witness**, not lower bounds for the true error, lower bounds on all possible algorithms, main values or nonvanishing results.

## 7. B10–B13: two independent calibrations, neither a converse

### 7.1 What the finite columns measure

Center at $s=2+z$. With $f=s(s-1)\Gamma_{\mathbb R}(s)\zeta(s)$ and $H$ the analogous completed Dedekind numerator including the discriminant factor, $f(2)=\pi/3$. Truncate modulo $z^n$ **after** scaling the variable by $R=\lceil\sqrt n\rceil$. Multiplication matrices compose, and $T_n(f)$ is invertible. Left multiplication takes the two-column equation for $(f,H/f;1)$ to $(f^2,H;f)$ bijectively in the same unknowns. The zero-second-column problem with right side $H$ instead gives the norm of the first column of $T_n(H/f)$. These are distinct experiments.

For an entire function of positive finite order a Cauchy bound on a radius $n^\delta$ with $\delta$ small gives a fixed saving over $\tfrac12 n\log n$ (also true for order zero). Conversely a nearest pole circle of radius $r$ contributes at index $k$ a sum of exponential polynomials times $r^{-k}$ plus an exponentially smaller remainder by subtracting the circle's principal parts. For the highest order on that circle a fixed Vandermonde block of consecutive coefficients ending at $n-1$ has maximum at least $c n^{m-1}r^{-n}$ for all large $n$; normalize by the highest power and absorb lower powers. This precludes any such saving infinitely often. This equivalence **needs an independent upper bound**. A function equal to $1+(z/15)^{256}/(1-z/15)$ passes the first 256 rows exactly despite a pole inside radius 16. Nor is rounding harmless: $14<|\rho_1-2|<15$, so the first radius crossing is 197.

### 7.2 Numerical proof, and a stronger possible-residue bound

The guided run rebuilds integer coefficients and GMP grids; the [independent calculation](../checks/astra63_w20_audit_w20_big5_turn1_check.py#L425-L589) forms neither from archived jets. The two nonreal polynomials have field discriminants $136^2,536^2$, indices 1,2 and signature $(1,2)$. Both are irreducible modulo 3 and have type $(1,1,3)$ modulo 11, so their closures are $A_5$. At 2 the maximal-order pairs are $(1,1),(4,1)$ in each; at 17 for 136 they are $(3,1),(1,2)$ and at 67 for 536 they are $(1,1),(2,2)$. Thus the latter two denominators coincide despite different inertia. At 41959 in the real field the denominator is $(1-X)^3$. The independent algorithm factors at every good prime, uses these maximal-order exceptions, and multiplies one geometric series per residue degree by an ascending sieve.

Apply Cauchy and $H(w)=H(1-w)$ **only to the entire numerator**. Its $k$-th scaled coefficient is the line-$c$ integral of $H(w)$ against $R^k/(w-2)^{k+1}+(-R)^k/(w+1)^{k+1}$, with $dw/(2\pi i)$. For the point $\rho_1$ the kernel is $2(w-1/2)/((w-1/2)^2+t^2)$, $t=\Im\rho_1$. Conjugate nodes combine exactly. All estimates below include both terms of the respective kernels.

For reproducibility, set $o=2,2,0$ respectively and define the integrated majorant
\[
 F(x,\alpha,Y)=\frac2\pi(q/\pi^{5/2})^x\pi^{-o/2}\Gamma(x/2)^{5-o}\Gamma((x+1)/2)^o
 \sec^{(5x+o)/2}\alpha\ e^{-vY}\big((x+Y)^2/v+2(x+Y)/v^2+2/v^3\big),\quad v=5\alpha/2.
\]
Here $q$ is the square root of the field discriminant. This integrates the gamma rotation bound times $(x+|y|)^2$ over both tails, accounting for both kernels of modulus at most one each. For truncation after $M$ move just the omitted integral to $r$, using $\zeta(5/4)<5$; the bound is $5^5 M^{5/4-r} F(r,1/8,0)$. For spacing $1/h$, Poisson summation of the finite Dirichlet polynomial integrand and opposite shifts of nonzero modes to 3 and $c+20$ give
\[
 32\left(\frac{F(3,1,0)R^{n-1}}{e^{2\pi h(c-3)}-1}+\frac{F(c+20,1,0)}{e^{40\pi h}-1}\right).
\]
Indeed each polynomial modulus is at most $\zeta(3)^5<32$, the left kernels cost at most $R^{n-1}$ and no singularity is crossed. The missing mesh costs $32 F(c,27/20,Y)$ by the decreasing integral comparison beyond $Y$. These bounds also dominate the point calculation since $\Re\rho_1=1/2$.

|$q$|independent $(M,c,h,Y,r,R)$|truncation, aliasing, mesh upper bounds|last $n$|natural log of norm (± $10^{-15}$)|
|---|---|---|---:|---:|
|136|(2300000,38,21,360,290,32)|$8.65\,10^{-318},2.55\,10^{-460},1.92\,10^{-345}$|1024|211.470928194966180|
|536|(9200000,38,21,360,290,32)|$6.66\,10^{-319},1.56\,10^{-458},8.25\,10^{-323}$|1024|258.069578443287981|
|41959|(18000000,29,12,220,68,23)|$2.14\,10^{-62},2.17\,10^{-142},5.80\,10^{-120}$|512|281.714588206333480|

**Numerical audit trail.** For block center $b$, expand $(1-u)^{-w}$ at $u=0$, $u=(b-m)/b$, $|u|\le1/12$. Integral Taylor remainder times the block sum of nonnegative coefficients $S$ costs at most $S\binom{c+Y+K-1}{K}12^c/(b^c11^{c+K})$. Choose $K$ for cost $\le10^{-490}$ per nonreal block, $10^{-256}$ per real block (singletons exact). Integer moments, Arb matrix products and direct Acb phases at each node avoid dependence on the supplied fixed-point grid. In that grid the ratio and first omitted term tests bound the binomial tail by a geometric sum; the coefficient moments scaled by $16^k$ cost at most $2^{40}5^5$ by nonnegativity and the block width, and scaled basis entries at most $(16/15)^{40+Y}$. Thus the checked precision inequality covers both floor errors, cross terms and final floors; phase error is propagated using true unit modulus, not iterating a rectangular overestimate.

An initial lower-precision independent pass with 230,000/900,000 terms was inconclusive for the deep nonreal rows: division magnifies small numerator errors by roughly $(R/|\rho_1-2|)^k$. It failed the finite-radius assertion; separating the reciprocal alone still gave a nonfinite log at row 768 for 136. Those grids were not accepted. The table uses new cutoffs and budgets, 2112-bit quadrature (1152 for the successful real case), then an unscaled formal reciprocal at 8192/3800 bits and one scaling per column. All 2,560 final numerator intervals overlapped after rescaling. All 38 norm rows passed (14, 14, 10). Maximum finite quadrature radii were below $7.30\,10^{-345},3.47\,10^{-322},4.92\,10^{-99}$, respectively. The independent real ledger has 18,000,000 indices, ideal count sum 10,722,015 and maximum coefficient 350.

For that real case the point kernel has real coefficients and the point value is real by reflection and conjugation. The independent ball is contained in $[-2.14,2.14]10^{-62}$; using its unrounded radius and $|f'(\rho_1)|=0.00276543817843251\pm 2\,10^{-18}$ gives $|H(\rho_1)/f'(\rho_1)|<7.71\,10^{-60}$. The zero count through 18 is one on the positive side, and the derivative excludes zero. This refines the replay's $10^{-55}$ possible-residue bound, not an assertion of a pole or of cancellation.

**Control audit.** The two virtual series use primitive quadratic factors, with completed scale $39^s$ or $312^s$ and two odd gamma shifts. The 512-row log norms are $227.1051948821$ and $761.3264393623$ (± $10^{-9}$), both under the quarter threshold. For 1024, the first control uses a two-pole observer, **not** a direct Taylor run: the conjugate pair inside radius 18 is complete by the zeta count, and after subtracting the pair, Cauchy bounds the remaining column by $(M+\sum |r_j|/(18-|z_j|))\sqrt{\sum_{k<n}(R/18)^{2k}}$ for boundary maximum $M$, centered poles $z_j$ and residues $r_j$. The relative bound is below $3.382\,10^{-63}$; log norm $811.4841960264$, versus $1867.3035390463$ for the directly expanded second control (± $10^{-9}$). Only the first passes at 1024. The Euler-tail observer at radius $5/2$ has just the numerator pole at $1/4$: no denominator zero through height 5, and the first trivial zero is outside. Both scans used full angular boxes with finite-value guards; first positive lower bounds at 417 and 14 are properties of those observers. Virtual numerics here are audited **replays** rather than a third set of character computations.

### 7.3 B12: check the supplier before Cauchy

For nonreal quintics take a finite linear lift of the projective representation by Tate lifting and its second binary embedding with the same scalar action. Scalars cancel in the tensor after dividing by the common determinant. Its class values $(4,0,1,-1,-1)$ give the augmentation constituent. Projective conjugation is nontrivial in these two fields, so both lifts are odd. Odd Artin modularity and Rankin–Selberg for the two nontwist-equivalent forms give entire completion, with no contragredient pole. Inputs: Darmon–Rotger, *Diagonal cycles and Euler systems II*, proof of Thm 6.11 (representation identity only); Khare–Wintenberger, *Serre's modularity conjecture (I)*, Cor. 10.2(ii); Ramakrishnan, *Modularity of the Rankin–Selberg L-series, and multiplicity one for SL(2)*, Annals 152 (2000), Thm M. This route fails at oddness for 41959.

Duplication gives $g(s)=4A^s\Gamma(s)^2L_4(s)$ with $A=q/(4\pi^2)\in(1,14)$. For $\sigma\ge2$, bound by $4A^\sigma\Gamma(\sigma)^2\zeta(2)^4$. Reflection treats $\sigma\le-1$ (reflected real part at most $r-1$ on the radius-$r$ disk centered at 2). In the intervening strip both edges have the common bound at 2. Finite order follows also from the quotient of finite-order completions after removal of poles; damping by $e^{\delta s^{2m}}$ with odd $m$ sufficiently large proves the bounded-strip estimate on letting $\delta\downarrow0$. The disk bound is consequently $4A^{r+2}\Gamma(r+2)^2\zeta(2)^4$. Cauchy at $2R$ and summing the squares of $2^{-k}$ cost at most $2/\sqrt3$. The resulting prefactor $8\zeta(2)^4/\sqrt3<64$. With $v=\sqrt n\ge16$, $2R+2\le 9v/4$ and $2R+1\le35v/16$, so
\[
 \log C_n<\log64+(9v/4)\log14+(35v/8)\log(35v/16).
\]
Divide by $2v^2\log v$: all terms decrease, including the last proportional to $(1+\log(35/16)/\log v)/v$. At $n=256$ the integer $64\cdot14^{36}\cdot35^{70}$ has **503 bits**, hence is below $2^{512}=256^{256/4}$. This proves the strict quarter bound for all requested integers, not an extrapolation from finite jets.

### 7.4 B13: which spaces admit the argument?

At sufficiently fine level $K_X=\omega^2(-C)$ by Kodaira–Spencer, with $C$ reduced. For an effective cusp divisor $D$ the obstruction to lifting a principal part of $\omega(D)/\omega$ lies in $H^1(\omega)$; its dual is $H^0(\omega(-C))=S_1$. The connecting homomorphism pairs by the **sum of differential residues**, with inverse characters and local frames accounting for widths. Perfect duality gives both directions. A general Mellin power/log term is not a finite Laurent principal part. Multiplication by an Eisenstein form just multiplies the transformation defect with its character and cannot create the missing period.

For either invariant density use determinant-one cusp charts scaled to effective period one and strips $y\ge\theta/w_c$. Unfolding over stabilizers gives level-one multiplicity equal to the number of primitive bottom rows modulo sign with $|cz+d|^2\le y/\theta$. In a level-one fundamental domain the identity suffices at $\sqrt{3}/2$; at $1/2$, $|c|\ge2$ is impossible, and for $c=1$ the interval for $d$ has length $2\sqrt{2y-y^2}\le2$ wherever nonempty. Three integer choices occur only on a null set. Together with $c=0$ this gives at most three almost everywhere. Include central sign and translation monodromy in the frequency shift.

Fourier orthogonality gives $E_1(4\pi\nu\theta/w_c)$ for weight one and $\int_{2\pi|\nu|\theta/w_c}^\infty K_0(u)^2du/u$ for spectral parameter zero, both signs in the latter. Shift the integration origin; $K_0(x+y)\le e^{-y}K_0(x)$ by its positive integral. High frequencies $|\nu|>\kappa w_c$ therefore cost at most $3e^{-2\pi(\sqrt3-1)\kappa}$ times the full norm squared. The upper constant is 3 and the lower one at $1/3$ lies in $(0.35247076600922620,0.35247076600922621)$. Integral frequencies give wide-cusp limits 13,986 or 586,852,560 for the indicated prime and prime-square levels; at prime level the two translation characters are trivial for the cubic nebentypus. No assertion of modular membership follows.

## 8. Custody and complete command ledger

**Input binding.** Four read-only inputs, no other response tree used. Locations omitted by design. Both registers agree on B01–B14; S is not treated as a byte-identical copy of R.

|object|bytes|SHA-256|
|---|---:|---|
|S|119505|`1a89bcd01c88eb1f0fecd2fe5e5aac45d79a3ec915ba50d52d2a440a0c6084ef`|
|R|132631|`7336ec218f21226c112ddf30d519bcaae30c7194165d43ab1b0c8f5d5a66a8b7`|
|Z|5058342|`47ee7373c49a92c095548020f7e66b572192453207789786bc0475027c51bd1d`|
|G|19227|`79dd47733b8ed45fc073f678f9ec7f93eb242f2ceecf836e734fdcbd56f0b7ff`|

Only Z and G were sent as supplied inputs. Their hashes passed again **before** extraction in the new dedicated AWS directory. All 221 ZIP entries regular and distinct even after case folding; no encrypted, absolute, drive, backslash, parent, link or special entries. Sum of member sizes 29,364,670; CRC checks pass. The delivery manifest covers all other 220 entries, sizes and SHA-256; embedded R and G match. The 346,624-byte inner tar has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. One directory, 41 distinct regular Lean members. All matched the internal member list, line counts and hashes, the 41 loose sources and the synchronized source copies. The mirror has no Git database: rather than claim an independently observed remote HEAD, reconstructing the sorted mode-100644 Git blob/tree hash gave `8c3d5478ea29beb686fda26c93088e09b2f1e045`, exactly the baseline subtree. [Archive checker](../checks/astra63_w20_audit_w20_big5_turn1_check.py#L40-L94).

**Execution.** Dedicated CPU worker only. Isolated environment: Python 3.12.3 rather than the guide's 3.12.16; python-flint 0.9.0, SymPy 1.14.0, cypari2 2.2.4, linked PARI 2.17.2, GMP development 6.3.0, default C compiler GCC 13.3.0. No change to any shared environment. Only the guide and its twelve program files populated the fresh program directory. No pre-existing numerical receipts, grids, ledgers or bytecode populated its output tree. Eight concurrent chains respected the frontier dependency, repeated redirect paths and the explicitly requested restart. Repeated outputs were snapshotted before replacement. G line numbers specify the literal commands including all arguments; seconds are elapsed per invocation, rounded to milliseconds, **not** isolated CPU benchmarks. The only restart (G232) used the freshly produced G88 ledger, as required. Other optional flags mentioned only in prose were not substituted for commands.

|G line|mode|exit|seconds|comparison with stored evidence|
|---:|---|---:|---:|---|
|8|make output directory|0|0.001|new empty output tree|
|26|pin check/install|0|0.641|three requested pins satisfied|
|48|D selftest|0|5.231|bytes, final variant|
|49|D lift|0|4.435|bytes|
|50|A lift|0|0.131|bytes, lift output|
|51|A polar|0|0.108|bytes|
|52|A known case|0|0.155|bytes|
|53|zero-depth jet selftest|0|3.854|same selftest object as final 512 receipt|
|59|period selftest only|0|2.374|no separate stored JSON; matches all seven fresh period selftest payloads|
|60|frontier selftest only|0|0.081|same text as retained frontier selftest field|
|66|real sieve check to 50000|0|2.806|bytes, real selftest|
|74|class packet|0|103.216|only elapsed flag-1 time differs|
|88|genuine 2M|0|434.799|period, trace and arrays byte-identical; metadata matches D copy|
|105|genuine 1M|0|190.930|trace identical; finite sums, tails and rectangular boxes match; tighter bound, see below|
|111|V|0|15.127|bytes, E replay; trace also matches B|
|112|V prime|0|125.636|bytes, E replay; trace also matches B|
|113|Euler tail|0|2.481|bytes, E replay|
|114|cubic Euler tail|0|2.528|bytes, B and E|
|124|A polar repeated|0|0.082|bytes, both runs|
|132|frontier 48|0|36.947|bytes, including proposed witnesses|
|147|direct moment audit|0|11.084|bytes, **R polynomial48 independent moments**, not the older same-basename degree-32 file|
|159|136 depth 1024|0|418.019|plan, coefficient strings and norms identical; diagnostic differences below|
|160|536 depth 1024|0|448.317|same scope as 159|
|161|41959 depth 512 with point|0|70.215|plan, numerator, norms and residue JSON byte-identical|
|181|136 odd bounds|0|2.149|all four balls overlap independent evaluation and satisfy internal deep note §B-NEW4 ceilings|
|182|536 odd bounds|0|2.135|all four pass the same comparison|
|183|A known case repeated|0|0.078|bytes, both runs|
|191|136 budgets|0|2.138|three intervals overlap stored numerator diagnostics|
|192|536 budgets|0|2.172|three intervals overlap|
|193|41959 budgets|0|2.152|three intervals overlap|
|201|virtual 512|0|170.816|all stored fields equal, adds prime-only mode and threshold/pass annotations|
|202|second virtual 1024|0|423.926|bytes|
|203|V observer 512 scan|0|10.604|bytes, first positive 417|
|204|V observer 1024|0|17.009|bytes|
|205|tail observer 64 scan|0|11.833|bytes, guarded version, first positive 14|
|232|2M ledger restart|0|236.133|period byte-identical to G88 and both archived copies|

**Do not claim a bitwise universal replay.** Relative to B, most period metadata adds the basis convention, and the older controls lack the lower field. The G105 upper values now round up to $8.12449\,10^{-29}$ and $8.12448\,10^{-29}$ instead of approximately $1.149\,10^{-28}$; the same finite values and boxes coexist with the tighter disk triangle inequality. The V-prime and plain tail upper fields also differ from the older B copies but match E. The nonreal numerator JSON adds odd-shift count 2. Finite-arithmetic log radii changed from approximately $-369.55481489004$ to $-369.55481489255$ and $-345.68814728824$ to $-345.68814728617$; these diagnostics are **not** equal intervals. All 2,048 serialized coefficients still agree exactly. No attribution of the diagnostic drift to a specific compiler or platform is needed. The fresh deep sieve hashes (excluding their count trailers) are:

* 136: `3947bd42a50d689ffa84e44e16fc88aeff0071d7a06c613ec1f677618324c9b5`.
* 536: `65dbc3bcc9aa23f06ee0e59a165e35f9319ed8657b13c94372ab3b2fc59501dd`.
* 41959: `cc146f5da34181ca2fdf28b5b7521f099a8d4e1781ad3bebefd969945ca77238` (also matches the deep note §B-NEW5).

The archive does not include those three full binary grids or full deep coefficient files. No byte comparison is claimed for absent objects. The G53 and G60 matches are subobjects; G59 is a consistency check, not comparison with an absent receipt.

**Independent reproduction.** With the three package pins, run `python -u <verifier> <certificate-zip> --selftest` for the guarded quick and full frontier sections; omit `--selftest` for the whole independent computation. `--part` accepts `small`, `fields`, `period`, `frontier`, `136`, `536`, `41959` as separate restart units. No delivered code is imported or executed by the verifier. Field equations and rational coefficients are authenticated mathematical inputs; stored intervals are comparisons, not numerical premises. The audit ran by section, with the independent contour retries described in §7 and the [mutation suite](../checks/astra63_w20_audit_w20_big5_turn1_check.py#L692-L759) separately. It rejected 23 perturbations: six path/link variants, two ledger byte changes, Fricke sign, vertical scaling, decoy sign, nonfinite/reversed/straddling signs, obsolete degree, off-by-one row and radius, and in each of two rows a changed witness, wrong moment normalization and omitted second tail. The arithmetic tests do not mechanically prove the analytic lemmas.

## 9. Strict separation and handback

**List B — retained.** The scoped results in §1 with B02 read as multiplication; all-orders mass and the stronger one-sided amplitude constraint in §2.5; genuine arithmetic, point estimates with a passing countermodel, signed Mellin carrier, adjacent-integer tail certificates, finite columns and the improved possible-residue ceiling. The all-$n$ theorem requires the established nonreal input; the frames require membership. No conflict with the existing [Booker entry](../../wiki/pages/07-artin-and-converse.md#L47) is implied.

**List A — open.** No independent genuine upper bound on polar mass, no effective onset/density, no numerical horizontal maximum, no exact period, modular carrier, even all-$n$ saving, cross-zero separation or individual pole exclusion. Neither companion main value was computed. The [Artin quantifiers](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L51), [two Dedekind clauses](../../statements_only/statements_only/DedekindConjecture.lean#L10-L24) and [ERH target](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L14) are untouched, as are ABC, Axiom D and GEOM. **Gate C remains 0/6**.

**Next test.** Control the raw principal coefficients of one genuine twist on a single half-strip using independent arithmetic, with no assumed pole-free contour. Even a bound $J_\rho=O(X^{-3/2-\eta})$ there for some fixed $\eta>0$ contradicts §2.5. A smaller pointwise signed defect does not.

Digest convention: the verifier hash is literal. To avoid circular Markdown hashes, zero just the 64 hex digits in each of the `report` and `inbox` lines below before hashing either Markdown file (UTF-8, LF). The separate handback gives all three literal file hashes.

```yaml
completion_record:
  proved: "For each twist of a genuine even irreducible Artin doublet over Q with a polar twist, each height sign and every eta > 0, limsup X^(3/2+eta) J is infinite."
  open_assumptions: "No genuine arithmetic upper bound, exact modular defect, even automorphy or companion main-value certificate."
  refuted: "Scalar averaging need not preserve coefficient value; a determinant-correct polar prefix patch defeats the point test."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — stronger one-sided amplitude target and tighter finite residue ceiling."
  audit_needed: "Cross-check the one-sided boundary argument in section 2.5 before promoting the sharpening."
  next_attack: "Bound the full raw principal-part mass on one half-strip for one genuine twist without assuming entirety."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_audit_w20_big5_turn1_and_theorems.md 02cc800134d9b6dc8f8d125acbad6cff15aa2d040ad29a258cee9e9ac85ea952"
    verifier: "attacks/checks/astra63_w20_audit_w20_big5_turn1_check.py eee43e77b2fd938329e07bf418dbe03ff51b4daab7ead28522ba25f34079be0f"
    inbox: "wiki/inbox/20261212-162347_astra63-w20_audit-big5-turn1-theorems_bdfe.md ea99e4a65313acd9d45a36af364d6df97d50f004d301d3707fa1ba7287053fe9"
```
