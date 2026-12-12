# Wave 20 · Round 6 · BIG7, ideal powers, projected lattices and random trace energy

12 December 2026 · Independent proof audit and fresh certificate replay · [Independent checker](../checks/astra63_w20_r6_big7_audit_check.py) · **Gate C 0/6 · HIGH**

**Decision.** Import the sharp $1/31$ depth-two coefficient, exact-new projection equality, prime-level average and the almost-sure random trace theorem with their stated domains. The random control separates finite total energy from sublinear energy. It cannot serve as a typical failure of the latter. The heat construction is a useful comparison of three distinct minima. No uniform seven-gate estimate follows.

**Independent advance.** At genuine depth three, for **each fixed integer $m\ge1$**, a family with $D_{F_3}\to\infty$ has
$$
\boxed{\quad E_{m,3}^{\rm full}/m\ \ge\ D_{F_3}/(232m+3)-O_m(1).\quad}
$$
At power 16 the six-column determinant gives **$1/4091$**. A narrower box improves this to **$1/3715$**. Section 3 uses a fixed quartic, a growing power of one fixed prime in $H$, and the norm of the actual ideal. The submitted B20 gives only a logarithmic lower rate. Neither lower bound contradicts absolute shortness.

## 1. Claim ledger and evidence boundary

**44 tests · 33 VERIFIED · 6 QUALIFIED · 5 REFUTED**. The rows distinguish submission claims from tests of stronger readings, earlier proposals and the new calculation. Section numbers B, C and E refer to the submitted papers, identified by the hashes in §7. Proof verdicts are mathematical review. The executable evidence covers the finite subclaims specified below.

| ID | Claim tested | Verdict | Finding |
|---|---|---|---|
| A1 | B3, contraction and tame saturation | VERIFIED | Absolute different of the base is essential. |
| A2 | B4–B5, line formula and mixed class | VERIFIED | Two independent disjoint discriminant costs. |
| A3 | B9, B13, full octic lattice | VERIFIED | Odd dyadic valuation gives different 79 and eight integral sectors. |
| A4 | Global shortest vector always on the canonical line | REFUTED | Already false at $(11,23,34)$. |
| A5 | B10, B13.2, second actual minimum | VERIFIED | Sector two at $(786,1,787)$. |
| A6 | B15, small minimum and ratio | VERIFIED | Sector one has cost 494615000. |
| A7 | B14, finite strict exceptions | VERIFIED | 87 among 135595 eligible triples through 1000. |
| A8 | Optimality of $1/30$ | REFUTED | It remains an admissible upper coefficient. |
| A9 | B5.1, B11, line sharpness | VERIFIED | $1/31$ at eight, $4/(15m+4)$ for fixed multiples of eight. |
| A10 | B16 and octic lower supplement | VERIFIED | All sectors, with the extra coprimality sieve. |
| A11 | B18–19, norm class survives | VERIFIED | Direct calculation on the full ideal below. |
| A12 | B20, every $\kappa<1/8$ | VERIFIED | Follows also from the stronger independent argument. |
| A13 | New depth-three linear lower family | VERIFIED | Every fixed positive power, §3. No optimality assertion. |
| A14 | Passage from surplus control to the absolute problem | QUALIFIED | The moving height term remains. |
| M1 | C7, all-cusps equals Néron | VERIFIED | Squarefree level and differential slash normalization. |
| M2 | C7, whole exact-new projected lattice | VERIFIED | $O_N^2$ is identity on that space. |
| M3 | One $U_2$ always clears | REFUTED | Denominators $4,2,1$ at 110, 210 and 2534. |
| M4 | C7, displayed $O_{110}$ | QUALIFIED | Valid shortened operator, different from the universal expression. |
| M5 | C6, fourteen levels and 32 rational forms | VERIFIED | All responses agree, normalization of orders only through 210. |
| M6 | C3, local conductor length | VERIFIED | Generic generator after unramified base change. |
| M7 | C8, C11, actual response minima | VERIFIED | Dimension-weighted geometric mean, unnormalized measure. |
| M8 | C11, exceptional dimensions | VERIFIED | $5/[3(A+1)]$ for fixed $A>2/3$. |
| M9 | C10, complement determinant and area | VERIFIED | Connected optimal elliptic quotient in the semistable range. |
| M10 | Uniform prescribed-form conclusion from the average | QUALIFIED | Needs selected complementary height. |
| E1 | E3.1–3, squarefree shell and Walsh law | VERIFIED | Cross terms at equal squarefree kernel retained. |
| E2 | E3.4–6, uniform Bessel tail | VERIFIED | Ratio below $1/20$, including zero leading coefficient by domination. |
| E3 | E3, E6, linear ensemble expectation | VERIFIED | Both bounds, upper via a causal cutoff below. |
| E4 | Linear expectation forces almost-sure failure | REFUTED | Exactly this ensemble passes almost surely. |
| E5 | Critical cutoff mass CC6–15 | VERIFIED | Size-biased blocks, local continuity and stopping. |
| E6 | CC8 wording for small primes | QUALIFIED | Enlarging a constant cannot force the literal $1/2$ cap at every prime. |
| E7 | AS7–25, full trace conclusion | VERIFIED | All cutoffs, no sparse interpolation. |
| E8 | Meromorphic boundary and infinite total energy | VERIFIED | Compatible with almost-sure sublinearity. |
| E9 | E1, one-sided Booker consequence | VERIFIED | Pole hypothesis explicit in List A. No bound on inverse jets. |
| E10 | E11, common degree-ten denominator | VERIFIED | Two induction differences including ramified factors. |
| E11 | Convexity plus reciprocal derivative strategy | QUALIFIED | Exponent comparison only for the specified hypothetical envelope. |
| E12 | Degree-120 carrier and both lifts | VERIFIED | Normality, cyclic quotient and inertia checks. |
| E13 | Signed $64^4$ coefficient packet | VERIFIED | Rebuilt through the opposite lift, including index primes. |
| E14 | Finite raw signed Gram | VERIFIED | Scalar diagnostic only, explicit fourth polynomial cross-check. |
| U1 | Noncommutative datum and character test | VERIFIED | Integral virtual characters and the full group. |
| U2 | Gaussian limit and Euclidean Poisson | VERIFIED | Positive-rank discrete image, intrinsic span. |
| U3 | Octic planes and linked theta translates | VERIFIED | Factor four for minima, gluing example for $m\ge2$. |
| U4 | Mesh interpretation and lattice hypotheses | QUALIFIED | Finite integral lattice and controlled cutoff required. |
| U5 | Covolume and formal duality alone force uniform repulsion | REFUTED | Unimodular diagonal family. |
| V1 | Fresh full replay and manifest | VERIFIED | Two independent extractions, separate supplementary scripts. |

## List B — LOAD-BEARING PROVED

### 2. Depth two, actual ideals and the sharp slope

**[PROVED-FULL · A1–A3]** Write $D_K=\log|\operatorname{disc}K|/[K:\mathbf Q]$. For $a,b>0$, $(a,b)=1$, $b$ odd, put $c=a+b$, $H=a+c$, $\omega^2=-ac$, $F=\mathbf Q(\omega)$, $u=(b+2\omega)/H$. Put
$$
 y=1-u^4,\qquad s=2u^4-1,\qquad s(v^2+1)=2v,\qquad t^4=1-v^4,\qquad L=F(v,t).
$$
Write $\mathfrak b(v)$ for the denominator ideal, $\mathfrak D$ for the different, $I_m=(\mathfrak b(v)\mathfrak D_L^{-1})^m$, and $\lambda_m$ for the least nonzero weighted sup norm with embedding weights $\max(1,|v|)^m$. The surplus is $\log\lambda_m-m(h(v)-D_L)$. With $m=8k$, restrict to $\Theta^kF$, $\Theta=(t/v)^8s^8u^{-16}$ for the line version. The product formula on $(x)I_m^{-1}$ gives nonnegative surplus.

From $v+v^{-1}=2/s$ one gets $(1-v^4)^2=64v^4u^4y/s^4$. Its modulus makes the weighted absolute value of $\Theta$ independent of the reciprocal choice and of $t$. Conjugation gives global flatness here. For the relative construction over any number field omit $uy s=0$. At a base prime write $a_2=v_P(2)$, $r=v_P(u)$, $d_F=v_P(\mathfrak D_F)$, and $d_w,e_w$ for the relative different exponent and index. In base units the absolute value of the valuation of $v$ is $\max(0,v_P(s)-a_2)$. Substitution gives for $J_m=\Theta^{-k} I_m\cap F$
$$
v_P(J_m)=k(12r-v_P(y)-4\min(v_P(s),a_2)-6a_2-8d_F)
-\left\lfloor m\min_{w\mid P}d_w/e_w\right\rfloor .
$$
The minimum precedes rounding since every extension must accept the scalar. At odd primes $r<0$ gives index one, $r>0$ gives $2/(2,r)$, and $r=0$ gives $8/(8,v_P(y))$ with the zero-valuation convention. Indeed the two nonunit cases at $v=\mp1$ have $t$ valuations $r/2$ and $v_P(y)/8$. At a zero of $s$, the zero and pole branches have integral valuations and unramified unit radicals. Thus $Q=(\Theta^k)J_m\mathcal O_L I_m^{-1}$ is integral and dyadic. The Eisenstein derivative bound $d_w/e_w\le1-1/e_w+v_P(e_w)$ with $e_w\le8$ costs at most $4\log2$ in $\log NQ/(m[L:\mathbf Q])$.

For imaginary quadratic $F$, let $\mu$ denote the smallest integral norm in a class. The correspondence $\alpha\mapsto(\alpha)J_m^{-1}$ and flatness give
$$
E_m^{\rm line}/m=\log NQ/(m[L:\mathbf Q])+\log\mu([J_m]^{-1})/(2m).
$$
At split $p^h\parallel H$ orient $P_p$ toward the zero of $u$. For $m=8$ the two exponents are $12h-4{\bf1}_{2\nmid h}$ and $8h$. Other odd contributions are principal, by conjugate equality or even exponent $-v_p(ac)-15$ at a ramified prime. Put $A=\prod P_p^{\lfloor h/2\rfloor}$ and $B=\prod_{h\ {\rm odd}}P_p$. Since $(A^2B)^2=(b+2\omega)$, the class is $[A]^8=[B]^{-4}$ modulo dyadic correction. After removing rational powers the correction or its inverse has integral norm at most $2^{32}$ by the local bound at split 2, and at most 2 in the ramified case.

For $M=\log\mu([J_8]^{-1})$, quadratic Minkowski gives $2M\le\log\operatorname{sf}(ac)_{\rm odd}+3\log2$. The oriented representative gives $M/4\le\log\operatorname{sf}(H)+8\log2$. The first support costs $15/16$ per log prime by total index 16. The second costs $1/4$ because only one of two sides ramifies with index two. They are disjoint. Hence
$$
D_L\ge(31M-77\log2)/16,\qquad
E_8/8\le E_8^{\rm line}/8\le D_L/31+(4+77/496)\log2.
$$
The extra $1/16$ in the coefficient of $M$ is the gain over plain reduction.

For odd $k_2=v_2(ac)$ the unique dyadic prime of $F$ has $v_P(2)=2,d_F=3$. The identity $y=-8b\omega u^2/H^2$ gives $v_P(y)=6+k_2$. Put $\phi=t^2s/(vu)$ and $a_0=u^2-\phi^2/8$. Then $\phi^2=4(1-sv)/u^2$, $a_0^2=sv$, $\psi=ts/a_0$ has $\psi^2=u\phi$ and $\psi^8=64u^4y$. Conversely these recover $v,t$. The odd valuation $18+k_2$ forces degree eight, with relative different exponent $8\cdot6+7=55$ by replacing the generator by a monomial uniformizer. The absolute exponent is 79. Here $Q=1$ and $v_P(J_8)=-(6+k_2)-91$ is even.

Put $h_P=v_P(64u^4y)$, $C_j=\prod P^{-\lfloor jh_P/8\rfloor}$ and $M_j=J_8 C_j$. The integral sum of the $C_j\psi^j$ has local discriminant exponent $8v_P(8)+8-(8,h_P)$ by summing the floors. This is the maximal discriminant at 2 and the tame discriminant elsewhere. Fourier orthogonality over the eight extensions of one complex embedding bounds the supremum below by each monomial norm. A single shortest monomial attains it. Thus
$$
 e^{16E_8}=\min_{0\le j<8}Z_j\mu([M_j]^{-1})^8,\qquad Z_j=\prod_P (NP)^{jh_P\bmod8}.
$$
The exponent follows by taking the sixteenth power of the modulus, using $|\alpha|^2=NM_j\,\mu_j$ at the minimum and $|\psi|^{16}=|N_F(64u^4y)|$. The same decomposition with the $\sqrt2$ complex Minkowski convention gives squared norm $16C^2\sum_j|\psi|^{2j}|\alpha_j|^2$, $C$ the flat weight. The Euclidean minimum equals four times the sup minimum. Mixed vectors need not have constant modulus.

**[EXACT-COMPUTED · A5–A7]** The checker constructs a primitive ideal by CRT on the oriented split roots, then reduces $(n,-2r,(r^2+ac)/n)$ for $(n,\omega-r)$. This avoids the submitted ideal multiplication implementation. For squarefree $abc$ here the signed split exponent is $8\lfloor h/2\rfloor-jh-\lfloor jh/2\rfloor$, and the extra dyadic class is $\lfloor19j/8\rfloor\bmod2$.

| Triple | Eight reduced minima | Winning sector | Winning cost |
|---|---|---:|---:|
| $(11,23,34)$ | 15, 1, 3, 17, 13, 2, 3, 11 | 1 | 494615000 |
| $(786,1,787)$ | 262, 33, 3, 727, 131, 66, 3, 429 | 2 | 40168404077442624 |

In the first row $J_8=q_0 P_3^8$ for $q_0=3^{16}5^8/[2^{49}(11\cdot17\cdot23)^8]$, with $\omega=2,1$ modulo $P_3,P_5$ respectively. The norm of $283+7\omega$ is $15\cdot3^8$ and its factors are $P_3^9P_5$. The inverse-class form reduces to $(15,8,26)$. Sector one has $M_1=(9q_0/2)P_3^5\bar P_5$ generated by $(9q_0/2)(29-\omega)$ since the norm of $29-\omega$ is $3^5\cdot5$ and both conjugate residues are units. This is an actual ideal element after multiplication by $\Theta\psi$. Its sixteenth-power ratio to the line is $791384/4100625$. In the second row $Z_2=16(618582)^2$ and $\mu_2=3$. The full submitted census, regenerated through $c=1000$, has 202861 primitive odd-$b$ rows, 135595 in scope and 87 strict improvements (83 in sector one, four in two). Only the two displayed rows and matching-family samples were independently reduced here.

**[PROVED-FULL · A9–A10]** Choose squarefree $r\equiv3\bmod8$ in $[P,2P]$, odd $q$ in $[4P^{3/2},5P^{3/2}]$, $(r,q)=1$, $H=rq^2$, $b=1$, $a,c=(H\mp1)/2$ squarefree. The good odd density is $1-4/\ell^2+3/\ell^3$ by counting the forbidden pairs modulo $\ell^2$. The common-divisor and square-in-$r$ tails vanish after fixed-cutoff sieving. For $\ell\le5P^{3/2}$ each sign has at most two simple roots for $q$ modulo $\ell^2$ at fixed $r$, giving tail $O(P^{5/2}/Y+P^{5/2}/\log P)$ above $Y$. Larger squares give $rq^2-2k\ell^2=\pm1$, $k\le P+1$. For fixed $r,k$ and sign the quotients of $q\sqrt r+\ell\sqrt{2k}$ are integral norm-one elements of $\mathbf Z[\sqrt{2kr}]$. Successive ratios are at least $2+\sqrt3$ and the square case is impossible by difference of squares. Thus $O(P^2\log P)$ large-square pairs suffice. The positive product survives.

The oriented ideals of norms $r,q$ are now $B,A$, $C=BA^2$, $[C]=[R_a]$ for $R_a=(a,\omega)$ by $(a+\omega)=R_a\bar C$. Reduction of $B^4$ gives minimum $r^4$ since $H\ge2r^4$ and the reduced last coefficient is at least $r^4-1/(4r^4)$ and integral. The other sectors have
$$
 Z_j=(ac/2)^j 2^{19j\bmod 8} r^{4(j\bmod2)},\quad
 [M_j]=[B]^{-4-j-\lfloor j/2\rfloor}[A]^{-3j}[P_2]^{-\lfloor19j/8\rfloor}.
$$
The first three inverse classes have representatives $R_aB^4A,R_aB^4,P_2B^4A$. In the first, write $\alpha=ax+\omega y$. Small size $|x|+|y|<rq$ forces $x+y=0$ modulo $rq$, hence equality, then $r^3\mid x$ by $v_{P_p}(a-\omega)=1$ over $r$. Since $q<2r^2$ this forces zero. For the second replace $rq$ by $r$ and argue identically. For the third use $\alpha=2x+\omega y$ and separate $y=0$ from $y\ne0$. Consequently
$$
\mu_1^2\ge r^7/2,\quad\mu_2\ge r^2/2,\quad\mu_3^2\ge r^5/100.
$$
For $j\ge4$ the residue factors alone suffice ($Z_4=(ac)^4$). Hence the full cost is at least $r^{32}/16$. Both surpluses divided by eight are $\frac14\log r+O(1)$ while $D_L=\frac{31}4\log r+O(1)$. For the line at fixed $8\mid m$, use $B^{m/2}$, $q\asymp_m P^{(m-2)/4}$ starting at $2^{m/4}P^{(m-2)/4}$. The same tail proof and reduction give the lower coefficient $4/(15m+4)$, matching the upper from $M/(m/2)\le\log\operatorname{sf}(H)+O(1)$. This last proof concerns only the line.

### 3. Genuine depth three, from logarithmic to linear

**[PROVED-FULL · A11–A13 · independent strengthening]** The proof below first gives $1/(256m-5)$ with six columns. An anisotropic version at the end gives **$1/(232m+3)$**, hence **$1/3715$ at $m=16$**, with a stronger limiting statement about the optimal coefficient. These are lower families for absorption in the actual tower. No assumption on the existence of an absolute section enters.

#### 3.1 Descent without a power restriction

Use $F_1=F$, $F_2=L$, $u_2=v$, $t_2=t$. On the chosen branch put
$$
 u_3=(v^2+t^2)/(v^2-t^2),\quad
 t_3^4=1-u_3^4=-8v^2t^2/(v^2-t^2)^4,\quad F_3=F_2(t_3),\quad d=[F_3:F_2]\le4.
$$
The reciprocal branch has the same denominator calculation with the other sign. Work with $H=5^h X$, $h\ge3$ odd, and $a=(H-b)/2$, $c=(H+b)/2$. Require $H\equiv3$, $b\equiv1\bmod 16$ and $5\nmid Xb$. Require
$$
 X,\ a,\ c,\ b,\ T=H^4+32H^2 b^2-32 b^4
$$
squarefree and pairwise coprime. Then $v_2(ac)=1$ and $5\nmid acT$. Let $P$ be the selected prime over 5, $S$ the oriented product over $X$, $B=PS$. Since $(b+2\omega)=(P^hS)^2$, $[B]^2=[P]^{-2(h-1)}$. Work modulo the dyadic class of norm at most two until the last step.

The zero divisor of $s$ is $(\eta)$ with $\eta=2b^2-H^2+12b\omega$, since $2(b+2\omega)^4-H^4=(b+2\omega)^2\eta$ and $N\eta=T$. Four extensions have poles of $v$ at each zero, giving $N_{2/1}\mathfrak b(v)=(\eta)^4$ away from 2. The two terms $v^2,t^2$ have equal poles and their leading ratio squares to $-1$, so neither sum nor difference cancels at an odd pole. At integral places they cannot simultaneously vanish in both signs. Hence, off 2,
$$
 \mathfrak b(u_3)_{F_2}=(v^2-t^2)\mathfrak b(v)^2 .
$$
Its norm class downstairs is trivial modulo the dyadic class. Extending it to $F_3$ raises its norm to the $d$th power. This is why no $\Theta^{m/8}$ or divisibility condition on $m$ is needed.

At odd primes let $R$ be the product of primes of $F_2$ with odd valuation of $vt$. They have relative index two in $F_3$ by the fourth-root equation and tameness, the others are unramified. There is such a prime over $ac/2$, so $d$ is even. The following are exponents at primes of $F_1$ in the two indicated norms.

| Support | $N_{2/1}\mathfrak D_{F_2}$ | $N_{2/1}R$ | Reason |
|---|---:|---:|---|
| odd ramified prime over $ac$ | 15 | 1 | index eight over $F_1$, $t$ order one |
| each prime over $b$ | 7 | 1 | same relative index, base unramified |
| selected over $H$ | 4 | 4 | index two, $t$ order $v_p(H)$ odd |
| conjugate over $H$ | 0 | 8 | unramified, same odd order |
| prime of $(\eta)$ | 0 | 4 | simple zero, only the zero branch of $v$ counts |

The other odd primes are units for the relevant divisors. The odd ramified product differs from $(\omega)$ by the dyadic prime. Thus the two classes in the table are $[B]^4$ and $[B]^{-4}$. The relative different contributes $R^{d/2}$ after norm to $F_2$. Transitivity now gives, **for every $m\ge1$**,
$$
 [N_{3/1} I_m(u_3)]=[B]^{-2md}[P_2]^\epsilon
 =[P]^{2md(h-1)}[P_2]^\epsilon,\quad \epsilon\in\{0,1\}.
$$
The distinction between the absolute and relative differents changes the sign and size of the exponent.

Put $K=2md(h-1)$. At $ac\ge5^{2K}$ the primitive ideal $P^K$ has minimum class norm $5^K$. Indeed its basis $(5^K,\omega-r)$ gives leading coefficient $5^K$, and the last coefficient after centering is at least $ac/5^K$. Inverting preserves minima. Multiplication by $P_2$ loses a factor at most two since $P_2^2=(2)$. For any $0\ne x\in I_m$, the integral ideal $N_{3/1}((x)I_m^{-1})$ belongs to the inverse class. Taking the geometric mean of the weighted magnitudes proves
$$
 E_{m,3}^{\rm full}/m\ge (h-1)\log5/8-\log2/(16dm).
 \tag{1}
$$
Also $N_{2/\mathbf Q}R=(ac/2)b^2(\operatorname{rad}H)^{12}T^4$. Odd ramification and the bounded-degree dyadic different bound give
$$
 D_{F_3}=\tfrac{15}{16}\log(ac)+\tfrac78\log b+
 \tfrac14\log\operatorname{rad}H+4\log2+
 \tfrac1{32}\log N_{2/\mathbf Q}R+O(1).
 \tag{2}
$$
This independently verifies B19–20's class and discriminant computations. Their dyadic $4\log2$ is exactly $(79-15)\log2/16$ in $D_{F_2}$.

#### 3.2 A power saving on the fixed quartic

Fix $m$, let odd $h$ tend to infinity and take $U=16\cdot5^{8m(h-1)}$, $\theta=1/(8m)$. Use $3U/4\le H\le U$ and $U/4\le b\le U/3$. Thus $ac\ge5^{2K}$ even for $d=4$, and $5^h\asymp_m U^\theta$. We need $\gg_m U^{2-\theta}$ admissible pairs. The large-square estimate below is independent of any uniform binary-form sieve in a growing modulus.

* First impose the stated conditions at 2 and 5 and exclude squares of all odd primes $\ell\ne5$ up to a fixed $Y$ in $XabcT$. CRT in $(X,b)$ gives positive density bounded below independently of $Y,h$. At $\ell\ne2,5$ the scaling from $X$ to $H$ is invertible. The pair $H=\ell,b=1$ has valuation exactly one, and outside finitely many primes simplicity of the projective roots gives $O(\ell^2)$ bad pairs modulo $\ell^2$. The good product thus converges to a positive number. The fixed-modulus counting error is lower order uniformly as the residue sets vary.
* A common odd divisor of two different factors divides $H,b$ by the substitutions $0,\pm b$ for $H$, or $b=0$. The large common-divisor tail is $O(U^{2-\theta}/Y)$ by summing multiples in $X,b$. Squares in a linear factor cost $O(U^{2-\theta}/Y+U^{3/2}+U)$ by the one-variable count and $\ell\ll\sqrt U$. For $Y<\ell\le U^{1/4}$ in $T$, fix $H$ and count at most four simple roots in $b$ modulo $\ell^2$ outside the common-divisor case. This costs $O(U^{2-\theta}/Y+U^{5/4-\theta})$. One may now count only primitive $(H,b)$.
* For $U^{1/4}<\ell\le U^{7/4}$, the primitive slope $b/H$ occupies at most four congruence classes modulo $\ell^2$. Within each, distinct slopes differ by at least $\ell^2/U^2$, and a primitive positive pair is determined by its slope. Summing $O(1+U^2/\ell^2)$ gives $O(U^{7/4})$.
* For $\ell>U^{7/4}$ write $T=k\ell^2$, $1\le k\ll U^{1/2}$. Choose an auxiliary prime $q\asymp U^{5/4}$ by Bertrand. Neither $k$ nor $\ell$ vanishes modulo $q$, and $q>U$. In the chart $x=b/H,\ y=\ell/H^2$ the equation is $ky^2=1+32x^2-32x^4$. There are at most $2q$ residue pairs. Over each, $2ky$ is a unit, so $y$ has an integral $q$-adic power series in $x-x_0$ by successive coefficient lifting at any one solution in that disk.
* Use the six columns $1,x,x^2,x^3,y,xy$, clearing each row by $H^3$. Every six-row minor is divisible by $q^{0+1+\cdots+5}=q^{15}$ by multilinearity of the power series. Repeated exponents give zero, and the row scalings are units. Its absolute value is $O(U^{18})$ since $\ell\ll U^2$. As $75/4>18$, it vanishes. A nonzero rational dependence $A(x)+yB(x)=0$ has degrees at most $3,1$. Elimination gives $kA^2-(1+32x^2-32x^4)B^2$, nonzero by separability, degree at most six. Thus each disk contributes at most six slopes, even when the two polynomials have a common root. This costs $O(U^{1/2+5/4})$ altogether.

Since $2-\theta\ge15/8>7/4$, first fixing sufficiently large $Y$ and then increasing $h$ leaves the required positive proportion. The proof uses a large prime in the determinant argument only after separating the medium range. Applying the same argument with a fixed logarithmic lower cutoff and no prescribed prime power gives the quartic tail needed by B20. On the full square use the two bounded projective charts for $(H,H-2Z)$, whose coordinates are $O(U)$, and allow signed nonzero $k$. Separability and absence of a rational root follow also from the quadratic $w^2+32w-32$ for the squared root. For nonprimitive pairs first separate by the gcd, sum the primitive bounds at $U/g$ for $g\le U^{1/8}$ and discard the larger gcds at cost $O(U^{15/8})$. A large prime dividing the gcd is paid separately by $O(U^2/Y)$. This bypasses any dependence on the precise cutoff in [Filaseta, Lemma 1 and p. 18](https://people.math.sc.edu/filaseta/papers/binaryfrmpaper.pdf).

Now $\log\operatorname{rad}H=\log H-(h-1)\log5$. Equation (2) gives $D_{F_3}=4\log U-\frac58(h-1)\log5+O(1)$. Equation (1) proves the advertised linear bound. This proves the submitted logarithmic claim for every fixed multiple of eight and each $0<\kappa<1/8$ as a consequence.

#### 3.3 Narrowing the box

**[PROVED-FULL]** Take $U^\beta/4\le b\le U^\beta/3$, $3/5+\theta<\beta\le1$, keeping the same $H$. Write $\sigma=1-\theta+\beta>8/5$. The target count is now $\gg U^\sigma$. The common divisor, linear and small-prime arguments work unchanged, with $O(U^\sigma/Y)$ plus errors bounded by $O(U^{3/2}+U^{5/4})$. For the medium range up to $U^\tau$, the slope interval is $O(U^{\beta-1})$ and cross determinants are divisible by **both** $\ell^2$ and $5^h$. The total is $O(U^\tau+U^{\sigma-1/4})$.

Choose $\delta>\sigma/2$ close enough to it that $\tau=(4+\delta)/3<\sigma$. We may take $\delta<\tau$. The large range $\ell>U^\tau$ has $k\ll U^{4-2\tau}$ and $q\asymp U^\delta$. Thus $k<q<\ell$ for large $U$. In the weighted chart use the primitive pair $(X,b)$, with $H=5^hX$. Divide by the coordinate that is a unit modulo $q$ and use $\ell$ divided by its square for the second affine coordinate. There are only two charts. The quartic after the substitution is still separable and the derivative with respect to that second coordinate is a unit.

Use all monomials of degree $j$ in $(X,b)$ and $\ell$ times all monomials of degree $j-2$ in $(X,b)$. There are $2j$ columns. Their determinant has exponent at most
$$
 (j^2-j+1)\sigma+2(j-1)
$$
in $U$ by adding the column bounds. The divisibility exponent in $q$ is $j(2j-1)$. Take a fixed sufficiently large $j$ since the ratio tends to $\sigma/2<\delta$. Elimination in each chart has degree at most $2j$ and is nonzero for the same reason. The cost is $O_j(U^{4-2\tau+\delta})=O_j(U^\tau)$. All error exponents are strictly below $\sigma$.

Now $ac\asymp U^2$, $T\asymp U^4$ and
$$
 D_{F_3}=\frac{49+15\beta}{16}\log U-\frac58(h-1)\log5+O(1).
$$
Thus (1) gives a denominator $4m(49+15\beta)-5$. Taking $\beta=3/5+\theta+1/(120m)$ gives $232m+3$. Letting $\beta$ decrease to $3/5+\theta$ proves that the infimum of admissible upper slopes is **at least $2/(464m+5)$**. Constants need not be uniform at the endpoint. At $m=16$ this lower bound is $2/7429$. No endpoint family with a uniform additive constant is asserted.

**[EXACT-COMPUTED]** The checker verifies squarefree factorizations at $(H,a)=(875,113),(21875,2729)$ for the original mod-eight conditions, divided differences through modulus $17^{18}$, and exponent accounting for six tensor powers and both possible $d$. These small pairs test local arithmetic only. The growing-box proof supplies the large reduced-class regime.

### 4. Exact-new projections, old congruences and averaged minima

**[PROVED-FULL · M1–M2]** Use weight two, trivial character, squarefree level $N$, the integral expansion lattice $\Lambda$ at infinity, and $\Lambda_{\rm ac}=\bigcap_{Q\mid N}W_Q\Lambda$ in differential slash normalization. The integral structure is the **primal** lattice of differentials. The perfect Hecke pairing identifies it with the trace dual of the full order, a different duality from taking its metric dual.

At a good prime the cusp criterion already gives the invariant differential lattice. At $p\parallel N$ the two component valuations are exchanged by $W_p$. Nonnegativity on both is precisely the dualizing differential condition, and invariant differentials are stable under the other involutions. This identifies $\Lambda_{\rm ac}$ with Néron cotangents. In [Edixhoven `2.5–2.9 and 3.1](https://arxiv.org/pdf/math/0312019), Proposition 2.7 kills the $p$-primary defect $M_p$ by $p$ for $p>2$, by 4 for $p=2$. Proposition 2.9 identifies $M_p[p]$ with lower-level differentials over $\mathbf F_p$ and makes $U_p$ zero there. In particular $2U_2x=U_2(2x)=0$, then $U_2^2x=0$. The extra level assumption in Proposition 2.10 is irrelevant.

The commuting product $O_N=U_2^{2{\bf1}_{2\mid N}}\prod_{p\mid N,\ p>2} U_p$ (omit 2 at odd level) maps $\Lambda$ into $\Lambda_{\rm ac}$. It preserves the old/new splitting and squares to identity on the exact-new part since $U_p=-W_p$ there. Hence $e_{\rm new}x=e_{\rm new}O_N^2x$ for every $x\in\Lambda$ proves
$$
 e_{\rm new}\Lambda_{\rm ac}=e_{\rm new}\Lambda .
$$
This is simultaneous, integral **image** equality, hence persists after any further projection from that image. It says nothing of the kind about equality of the full lattices.

There is a useful exact refinement of the [Round 4 oldform lower bound](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L129-L131). At each odd bad prime the index exponent is **exactly** $g(N/p)$. At 2 it is $g(N/2)+\dim_{\mathbf F_2}(2M_2)$. In an infinity basis the second summand is $\operatorname{rank}_{\mathbf F_2}(4W_2\bmod2)$, by representing $M_2$ as the image of $W_2$ modulo the integral lattice. Thus at 110 the index is $2^{5+1}5^2=1600$, yet all three exact-new rational spacings persist. The rank-one core obstruction there increased to $15/2$ squared, whereas at 330 the rank-60 upper bound fell below the old lower bound. These are worst quotients of varying cores, not exact-new images. The earlier 330 index gives three extra dyadic factors beyond $g(165)=21$.

**[EXACT-COMPUTED · M5]** All fourteen regenerated levels pass. Independently checked the 14 cup determinants and skew symmetry, genus, exact-new dimension by inclusion-exclusion with coefficients $(-2)^{\omega(d)}$, scaled involutions, integrality of $W_pO$, local ranks and response/degree records. The three nonzero extra dyadic ranks are 1, 1, 2 at 110, 210, 2534. At 2534 the Betti rank is 722, exact-new dimension 89 and index $2^{121}7^{44}181$. The nine degrees are $616,480,864,3744,1400,49500,756,1120,1260$. The three responses at 110 are reciprocals of $28,20,4$. All 32 forms use the registered matrices and the submitted reconstruction of the Betti planes. Independent rechecking of the summary records alone would not establish the plane identifications. There are thirteen full order normalizations, none at 2534.

**[PROVED-FULL · M6–M8]** Let $T\subset O=\prod O_i$ be a full reduced order in totally real fields, $I=[O:T]$, conductor $\mathfrak f$, $c_i=T\cap K_i$, $s_i=[K_i:\mathbf Q]$, $\sum s_i=g$. The subgroup $c_i$ is primitive in $T$, so extension of integer functionals gives projection $T^\vee\to c_i^\vee$ onto. In a local DVR base write $\delta=\operatorname{length}(O/T)$, $c=\operatorname{length}(O/\mathfrak f)$, $d=v(\operatorname{disc}O)$. Dualizing $OT^\vee$ gives $\mathfrak f$, hence $OT^\vee=\mathfrak f^{-1}O^\vee$. Enlarge the residue field by a finite unramified extension so a linear combination $\xi\in T^\vee$ avoids the finitely many proper subspaces missing a component's minimal valuation. Use a field size larger than the total possible number of geometric factors. Then $\xi T\subseteq T^\vee$ has determinant valuation $\delta-c-d$ versus $-\delta-d$. Thus $c\le2\delta$, or $N\mathfrak f\mid I^2$. Lengths over the extended DVR are unchanged, or uniformly scaled when counted over the original ring. Equality is equivalent to a free local trace dual, descending by faithful flatness.

Since $c_i\supset\mathfrak f_i$, each nonzero $\alpha\in c_i^\vee$ makes $(\alpha)\mathfrak f_i\mathfrak D_i$ integral. Applying AM–GM to the **squared** coordinates of $W_i\sigma(\alpha)$ for positive diagonal $W_i$ gives the actual Euclidean first-minimum inequality
$$
 \prod_i(\lambda_i/\sqrt{s_i})^{s_i}
 \ \ge\ \frac{\det W}{N\mathfrak f\,\operatorname{disc}O}
 \ \ge\ \frac{\det W}{|\operatorname{disc}T|}.
$$
At prime level all forms are new and $g(1)=0$ kills the whole local defect. Take $W$ to consist of unnormalized Petersson norm **squares**. Hecke duality gives infinity covolume $|\operatorname{disc}T|^{-1/2}$ in embedding coordinates. The map $f\mapsto2\pi i f\,dz$ has squared Hodge norm $4\pi^2\|f\|^2$. Orthogonality and the determinant norm give
$$
 \det W=|\operatorname{disc}T|\,e^{-2h_F(J_0(N))}(4\pi^2)^{-g}.
$$
Here $h_F$ uses the volume convention from the unscaled period area. [Jorgenson–Kramer Thm. 6.2 and Remark 6.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v170-n1-p01-p.pdf) give $(1/3+o(1))g\log N$ in their squarefree range prime to six and expressly separate the individual-height conjecture. The resulting $g$th root is at least $N^{-2/3-o(1)}$. No individual degree bound was used. For the tail, the cube Minkowski bound is $\lambda_i/\sqrt{s_i}\le\operatorname{covol}(\mathcal R_i)^{1/s_i}\le\max W_{jj}$. The standard fixed-weight upper bound $\max W_{jj}\le N^{1+o(1)}$ also follows at prime level by integrating over the translates of the level-one domain. There is the identity translate and $N$ translates from the other cusp with $f|S=\pm N^{-1}f(z/N)$. Enlarge to strips at $y\ge\sqrt3/2$, sum the $N$ shifts before Parseval, then use $|a_n|\le d(n)\sqrt n$. The latter contribution is $\ll\sum_n d(n)^2 e^{-\pi\sqrt3 n/N}\ll N^{1+o(1)}$. Comparing products yields exceptional dimension at most $(5/[3(A+1)]+o(1))g$ below $N^{-A}$ for fixed $A>2/3$.

**[PROVED-FULL · M9]** For a rational exact-level normalized form at squarefree $N$, use the optimal quotient $\pi:J_0(N)\to E$ with connected kernel $K_f$. [Agashe–Ribet–Stein Thm. 2.1](https://www.math.fsu.edu/~agashe/math/moddeg4.pdf) gives congruence number $m_f$ at every prime including 2. The primitive $f$ has projected coefficient spacing $1/m_f$. [Česnavičius Thm. 2.13, Cor. 2.14 and 3.14](https://arxiv.org/pdf/1703.02951) supply Manin constant one up to sign, smoothness and exact integral differentials. The complex integral homology sequence is exact by connectedness. Integrating a wedge of a differential from $E$ and lifts from $K_f$ first over the fibers multiplies the two determinant norm squares. Thus $\Delta h=h_F(J)-h_F(K_f)=h_F(E)$. Period area pulled back along the modular parametrization gives
$$
 m_f e^{-2\Delta h}=4\pi^2\|f\|_{\rm Pet}^2,\qquad
 \min_{\gamma\notin f^\perp}|\langle\gamma,f\rangle_{\rm Pet}|=(4\pi^2)^{-1}e^{-2\Delta h}.
$$
This is an exact reformulation for the two primal lattices. Arbitrary isogeny decompositions can lose integral factors.

### 5. The random ensemble passes the weak trace test

**[PROVED-FULL · E1–E3, E5–E8]** Fix one irreducible finite-image determinant-one doublet over $\mathbf Q$. Unitarize it. Nontrivial inertia has no common fixed vector since any $\mathrm{SU}(2)$ element with eigenvalue one is identity. Omit these local factors. Twist by independent fair signs at the other primes and extend completely multiplicatively. Use the translated variable $y=\pi^{-1}e^{-x}$ and
$$
 T(x)=4y^{3/2}\sum_{n\ge1} n a_n\varepsilon(n)K_0(2\pi ny),\qquad
 A(X)=\int_0^X |T(x)|^2\,dx .
$$
Translation by a fixed amount preserves sublinearity. We get $\mathbf E A(X)\asymp X$ and $A(X)=o(X)$ almost surely.

#### 5.1 Expectation, including all equal-kernel cross terms

The Euler product for $\sum\mu^2(d)|a_d|^2d^{-s}$ divided by $L(s,\rho\otimes\bar\rho)$ is absolutely convergent for $\Re s>1/2$ and positive at one. Brauer–Hecke line-one nonvanishing and Schur give a simple pole with no other boundary singularities. Wiener–Ikehara gives squarefree mass $\sim C_{\rm sf}z$, $C_{\rm sf}>0$. For unit roots $\alpha,\beta$, $h_{2j+1}(\alpha,\beta)=(\alpha+\beta)h_j(\alpha^2,\beta^2)$ for complete homogeneous polynomials. Therefore $|a_{dr^2}|\le d(r^2)|a_d|$ even with common factors and when $a_d=0$.

Walsh orthogonality groups $m,n$ by $mn$ square, for instance 2 and 8. Expectation is $16y^3\sum_{d\ {\rm sf}}d^2|\sum_r r^2 a_{dr^2}K_0(2\pi dyr^2)|^2$. For $u=2\pi dy\ge2$ the positive integral representation bounds the Bessel ratio by $e^{-(r^2-1)u}$. The tail relative to $|a_d|K_0(u)$ is bounded by $16e^{-6}/(1-4e^{-10})<100/2499<1/20$, using $d(r^2)\le2r$. At zero leading coefficient the entire inner sum vanishes. The shell $2\le u\le4$ thus gives lower limit at least
$$
16(19/20)^2 C_{\rm sf}\int_{1/\pi}^{2/\pi} t^2 K_0(2\pi t)^2\,dt>0.
$$
A prime-only shell loses a logarithm. The upper bound follows directly from the full causal construction below, avoiding a separate boundary passage for the Dirichlet series.

#### 5.2 Why critical mass vanishes almost surely

Write $L_P$ for the finite Euler product and $Z_P=|L_P(1/2+it)|^2/\mathbf E|L_P(1/2+it)|^2$. For $x=p^{-1/2-it}$ the normalized local factor is $1+\varepsilon_p r_p(t)$ with
$$
 r_p=\frac{2a_p(1+p^{-1})\Re x}{1+p^{-2}+a_p^2/p+2\Re x^2}.
$$
It has modulus parameter strictly below one, $r_p=2a_p\cos(t\log p)/\sqrt p+O(p^{-3/2})$ and $r'_p\ll(\log p)/\sqrt p$. Keep the finite small factors separately. The mean-one nonnegative martingale $W_P=|I|^{-1}\int_I Z_P$ converges almost surely on every fixed nontrivial compact interval.

Bias by first taking $t$ uniform in $I$ and then independent signs of means $r_p(t)$. The marginal density on finite sign prefixes is exactly $W_P$. Under the conditional law, $\log(1+\varepsilon_p r_p)$ has mean $r_p^2/2+O(r_p^4)$, variance $r_p^2+O(r_p^4)$. Fixed-field Chebotarev with its unconditional integrable error and partial summation give $\sum_{p\le P}a_p^2/p=\log\log P+O(1)$ and bounded oscillatory cosine sum at each fixed $t\ne0$. Hence the log-product has mean $\log\log P+O_t(1)$ and variance $2\log\log P+O_t(1)$. The exceptional height zero is null for this bias.

For $v_j=2^{j^2}$, $\log\log P_j=v_j$, Chebyshev and $\sum v_{j-1}/v_j<\infty$ bound the previous centered sum eventually by $\sqrt{v_j}/2$. Independent new blocks have variance $\sim2v_j$ and bounded sum of third absolute moments by $\sum p^{-3/2}<\infty$. Lyapunov gives a uniformly positive eventual chance of exceeding $2\sqrt{v_j}$. The two Borel–Cantelli applications therefore give centered gain $\ge\sqrt{v_j}$ infinitely often. Only the second application needs independence, under the fixed-height biased law.

A single high point would be insufficient. On $t+h/\log P_j$, $|h|\le1$, the mean log difference is minus a sum of Bernoulli relative entropies, bounded in modulus by $C\sum_{p\le P_j}(\log p)^2/(p\log^2 P_j)=O(1)$. The centered increment range per prime is $\ll|\Delta h|\log p/(\sqrt p\log P_j)$. Hoeffding and a dyadic grid with thresholds $C(u+\sqrt k)2^{-k}$ on mesh $2^{-k}$ give a total exceptional probability $O(e^{-cu^2})$. Taking $u=C'\sqrt{\log(j+2)}$ loses only $O(\sqrt{\log(j+2)})$ in the log. The interval length costs precisely $v_j$ in the log, cancelling the mean. For interior $t\ne0$, the biased $\limsup W_P$ is infinite. Integrate over $t$.

At first crossing $\tau_M$ of $M$, the finite-density identity on $\tau_M>n$ passes by bounded convergence to $0=\mathbf E[W_\infty{\bf1}_{\tau_M=\infty}]$. Under the original law the supremum is finite almost surely by martingale convergence. Taking the union over integers $M$ gives $W_\infty=0$. This proves convergence along **all** prime cutoffs. For an integrable nonnegative weight bounded on compacts, weighted mass is another positive martingale. Remove successively $[-R,R]$ using countably many compact statements and apply Fatou to the remaining mass. The limit has expectation bounded by every tail integral, hence vanishes.

#### 5.3 Fourier causality, tails and the analytic distinction

The local log expectation is $a_p^2/p+2(a_p^2-1)\cos(2t\log p)/p+O(p^{-2})$. For the centered adjoint trace $a_p^2-1$, cut at $\exp(C^2\log^2(3+|t|))$. The initial sum in absolute value costs $6\log\log(3+|t|)+O(1)$ before doubling. The rest is bounded uniformly by partial summation of the fixed-field error $O(xe^{-c\sqrt{\log x}})$ with $cC>2$. A fixed exceptional zero is absorbed. Thus $\mathbf E|L_P|^2\ll\log P\log^{12}(3+|t|)$. Apply weighted mass collapse with $\log^{12}(3+|t|)/(1+t^2)$.

Put $h_P(x)=e^{-x}\sum_{n\le e^x,\ P\text{-smooth}}a_n\varepsilon(n)\sqrt n$, zero for $x<0$. Each term is a translate of $e^{-x}{\bf1}_{x\ge0}$ times $a_n\varepsilon(n)/\sqrt n$. Absolute summability at fixed cutoff gives Fourier transform $L_P(1/2+it)/(1+it)$. Plancherel gives $\|h_P\|_2^2=o(\log P)$ almost surely and expectation $O(\log P)$. For $P=e^X$ the unrestricted $h$ equals $h_P$ up to $X$. Hence the same two bounds hold on that prefix, with $1+X$ for bounded $X$.

With $k_0(x)=4e^{-3x/2}K_0(2e^{-x})$, $k=\pi^{-3/2}(k'_0+k_0)$, integration by parts gives $T=k*h$. The kernel is superexponentially decreasing at the negative end and $O((1+x)e^{-3x/2})$ at the positive end. This justifies termwise integration and $\int|k(z)|\sqrt{2+|z|}\,dz<\infty$. The $L^2[0,X]$ norm of $h(\cdot-z)$ divided by $\sqrt X$ tends to zero at fixed $z$, bounded by a pathwise constant times $\sqrt{2+|z|}$. Minkowski and dominated convergence prove the claim. Minkowski in the joint space of outcomes and $x$ gives the expectation upper bound by the same deterministic majorant. Thus $A(X)/X$ fails uniform integrability. Changing finitely many signs convolves with summable shifts $O((j+1)p^{-j/2})$ in both directions, so Kolmogorov gives a zero-one law. Only the critical-mass argument determines which value occurs.

The stronger separation survives. On $\Re s>1/2$ the centered prime series converges locally uniformly almost surely by boundary $L^2$ martingale convergence on a countable rectangle exhaustion and Cauchy. Higher log terms converge absolutely. At a fixed $t\ne0$ the log modulus at $1/2+\delta+it$ has centered variance $\frac12\log(1/\delta)+O_t(1)$ and bounded drift, with the same Lyapunov bound. No fixed nonzero annulus retains positive probability, and division by $\log\delta$ tends in probability to zero. At $t=0$ the quadratic log term gives drift ratio $1/2$. Integer-order meromorphic germs are excluded by Fatou along a deterministic sequence and a countable union over rational heights and orders. For finite total $L^2$ mass, bilateral Mellin–Plancherel would give joint $L^2$ convergence of the gamma-weighted transforms on events with mass bounded by any fixed integer. Annulus escape forces the limit zero on each such event, impossible by the dominating first Bessel term at the negative end. Thus total energy is infinite almost surely. The entire negative-half transform does not change the boundary. Under $s=2+\kappa z/(1-z)$ its nearest point is $-3/(2\kappa-3)$ for $\kappa\ge3$, giving scalar root $5/3$ at four.

### 6. Binary arithmetic, the common denominator and the heat datum

**[PROVED-FULL · E10, E12]** For the spin irreducibles $2_a,2_b,4_s,6_s$, squares of degrees sum to 60. On $C_{10}$ the doublet weights are $\pm1,\pm3$ respectively, and the third and fifth symmetric powers have their usual odd weight strings. Inducing weight one or three gives the respective doublet plus $4_s+6_s$. In the dicyclic subgroup of order 12 use $\chi(r_6)=-1,\chi(s)=i$ with $s^2=r_6^3$. The $-1$ eigenspace in each larger spin has weights $\pm3$ exchanged by $s$, hence one copy of $i$. Neither doublet contributes. Dimensions exhaust the inductions. Artin formalism including inertia invariants yields the raw primitive identities $L(2_a)=F_{12,a}/H_{10}$ and $L(2_b)=F_{12,b}/H_{10}$, with one common entire denominator. At tame inertia orders three and six, induced conductor exponents are $(8,6)$ and $(12,10)$, both differences two.

For the quintic $X^5-X^4-18X^3-15X^2+13X+3$, the square discriminant $41959^2$, irreducibility modulo 2 and a three-cycle modulo 3 force $A_5$. The 24-degree field lies over the pentagon sextic with a cyclic quartic extension. In the certificate $X^4+A X^2+B$, $C^2=B(A^2-4B)$, so $\alpha\mapsto C/[\alpha(2\alpha^2+A)]$ squares to central negation. Irreducibility of the degree-24 norm identifies the field. In each factor of the degree-120 algebra the certified roots with unit denominators supply subdegrees 5 and 24. Their lcm is 120, proving irreducibility. Distinctness now proves splitting. The central preimage of $D_5$ admits the cyclic quartic quotient, excluding the split extension. This is $2.A_5$.

The quintic index cannot be 41959 by the discriminant-one obstruction. The unique triple root gives tame inertia three. Its action on the sextic consists of two three-cycles, forcing discriminant exponent at least 16 in degree 24. The integral basis attains 16. The compositum over the sextic therefore gives no new finite ramification. The imaginary lift has central conjugation $-I$ and twisting by $-41959$ gives the real lift with inertia six. Perfectness excludes a shared quadratic quotient. On the 24 cosets of the order-five subgroup, the new inertia has four orbits, explaining the real discriminant exponent 20. The ramified factor of each doublet is one.

**[EXACT-COMPUTED · E13–E14]** The independent route starts with the **real** degree-24 polynomial and basis. It checks the power-basis index from the discriminant and all basis multiplications. At projective order $e=1,3,5$, the $e$th Frobenius power must be identity or the nontrivial center. Test the generator off the real index. At the seven exceptional sign computations $2,5,47,101,7027,21467,2207411$, exponentiate on the full integral order modulo the prime and distinguish ranks zero and twelve after subtracting identity. This also works in characteristic two. Projective involutions have zero trace. For five-cycles use **minus** the norm of $(X^p-X)(X^{p^2}-X)$ in the quintic, since the two directed edge orbits reverse three edges in the ordinary Vandermonde. At 2 use the verified Frobenius lift $X^2+2X+2$ modulo four. Character orientation is fixed up to simultaneous exchange of the two conjugate doublets. Undo the real twist with the Legendre symbol modulo 41959, including at 2.

All **1077871** prime rows agree, including the ten original imaginary-order exceptions. The largest-prime recurrence in $\mathbf Z[\varphi]$, $\varphi^2=\varphi+1$, reproduces the entire **16777216** coefficient sequence with 8959836 nonzero entries. Both coordinates are signed little-endian 16-bit integers. The 67108868 bytes include the zero sentinel and have SHA-256 `b07c2964229d793f617e81178d4927ec12dc2d20d8928389511c72497a700361`. The first two million agree exactly with the separate shorter packet.

For $n=4$ the independent 196-bit Arb check sums the real twist using $z=-4\log m$, $K_4(z)=z(24+z(36+z(12+z)))/24$ and quadratic form $(x+y)^2+x^2+2y^2$. Among 808666 nonempty largest-prime groups, the scalar $G/D=1.9099892915297913\ldots$, within-group cross term over diagonal $6.0444302161288652\ldots$, and the part with $43\le p\le113$ is $0.53453355587875749\ldots$. Each interval overlaps the original with both radii below $10^{-40}$. The full signed sum includes the negative between-group contribution. Dropping unequal cofactors sharing a largest prime changes it. The original replay also checks the imaginary twist and all four cutoffs.

**[PROVED-FULL · U1–U3]** Interpret $\Lambda$ as a finite free abelian lattice with $R$ action. For $R=\mathbf Z[G]$, $G=2.A_5$, $g^*=g^{-1}$, the coefficient of identity in $x^*y$ gives a perfect rational pairing on the regular lattice, adjoint to left multiplication. This is an explicit instance of $(R,\Lambda,B,\Lambda^\#,A)$, not a commutative Frobenius lift. For a real integral virtual character, $K(g,h)=t(g^{-1}h)$ acts on irreducible blocks with eigenvalues $120n_i/\dim i$ by orthogonality. Positivity is exactly character genuineness in this class. The independent $\mathrm{SL}_2(\mathbf F_5)$ model constructs the two doublets by the quadratic-residue classes of the noncentral unipotents and symmetric recursion. For $6_s-4_s$ it gets eigenvalue $-30$ on $\chi_4$ and witness $-3600$. Of 14400 pairs, 10080 have zero defect and 2160 each have $\pm5$, giving mean square $15/2$. All 75 proper subgroups have vanishing defect. The package also checks the restricted kernels directly.

For $L=A\Lambda$ discrete of positive rank in its Euclidean span, divide out the lattice kernel and use the annihilator dual on the quotient. With multiplicity $b$ and length $\lambda$ of the first nonzero shell, polynomial lattice counting and a positive gap give
$$
 \Theta_L(t)-1=e^{-\pi t\lambda^2}(b+O(e^{-ct})),\qquad
 -\log(\Theta_L(t)-1)/(\pi t)\longrightarrow\lambda^2 .
$$
Periodizing the Gaussian and evaluating its absolutely convergent Fourier series at zero gives $\Theta_L(t)=t^{-d/2}\Theta_{L^*}(1/t)/\operatorname{covol}L$. The dual here is intrinsic Euclidean. Converting the trace dual uses the inverse adjoint of the comparison. The ideal trace dual is $\mathfrak b(v)^{-m}\mathfrak D_L^{m-1}$. Section 2 yields the product of eight plane theta series at scales $16C^2|\psi|^{2j}t$.

For orders the exact pairing $(T^\vee/O^\vee)\times(O/T)\to\mathbf Q/\mathbf Z$ is perfect by double duality. The heat sum is therefore a **sum of linked products** over the $I$ dual cosets, with each component shifted by that coset. The split order $x\equiv y\bmod m$ has dual $\mathbf Z^2+(1,-1)\mathbf Z/m$ in the sense of adjoining $(1/m,-1/m)$. For $m\ge2$ it has squared minimum $2/m^2$, while the independent projected product gives $1/m^2$. At $m=1$ both minima are one. The full and projected spectra answer different questions.

### 7. Replay, provenance and checker boundary

**[EXACT-COMPUTED · V1]** Content identifiers only. The 24082319-byte ZIP has 376 members, including the manifest.

| Input | SHA-256 |
|---|---|
| ZIP | `18c2ef569b1b268c17ea1a8d2bc89ab11edaa233720eb608f690b3abc3985ef8` |
| Manifest | `7848f79145c537c17300aa9f6567d3dd6fc2a3e317c9ef4a040cc1440568e9cf` |
| Report | `313454b317c25b22c00b42dd8ecf431c02c8a9636304324d53c2821454be9546` |
| Response | `1031ea1456685e8b10a6ee3488c62c78455bda804e62999428e602ea0839d300` |
| Statement archive | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |

The staged manifest matched the embedded one and **375/375** hashes passed. The fresh gate extracted separately in normal and optimized mode, ran package verification with four altered manifest controls, and performed full selftests in each tree. The package binds 41 statement files and 17 selections. No kernel compilation. Each run includes 49 science programs and two supplements, plus three full censuses, 13 order normalizations, signed regeneration and the fourth Gram. Runtime Python 3.12.3 in place of 3.12.16, otherwise SymPy 1.14, python-flint 0.9.0, cypari2 2.2.4 and PARI 2.17.2. Normal and optimized replays exited zero in 862.798 and 877.672 seconds, with empty stderr. Both 10763-byte logs matched each other and the supplied references byte for byte, SHA-256 `f7a5110dfa91e82368bfac9dfdc2bee4eec388f52170c82beae36f43bf3be03a`. Separate postflights on both output trees again accepted all 375 hashes and rejected the four manifest mutations.

Run the [independent checker](../checks/astra63_w20_r6_big7_audit_check.py) with `--selftest` for the standard-library checks, adding `--package DIR --gram` with the extracted package root for matrices, full opposite-lift reconstruction and the fourth Gram. It imports no submitted code. **36/36** bare optimized and **41/41** full normal mutations rejected, zero false accepts, both exits zero. The 36 overlap. The additional five independently corrupt orientation, central sign, order and the two trace coordinates of a prime row. The 36 cover local prices, two ideal minima, matching density, determinant exponents, exact indices, group and moment identities, mesh-independent scaling and packet size. They are finite checks of specific identities. No mutation count certifies the sieve, the martingale limit, the contour argument or external theorems.

Development failures retained for reproducibility. The first dyadic control charged $v_P(2)$ for $v_P(s)=0$, producing $-106$ instead of $-98$. That value is now a rejected mutation. The first independent grouped Gram encountered a nonfinite ball from generic exponentiation of a ball straddling zero. Explicit interval multiplication, finite checks on both enclosures and the original radius gate gave the values in §6. The submitted calculation already uses multiplication.


## List A — CONDITIONAL / PARTIAL / NUMERIC

### 8. One-sided Booker argument and the missing upper bound

**[CONDITIONAL · E9, E11]** The deduction is valid on its pole premise. No such genuine pole is exhibited. Start with a genuine irreducible even finite-image doublet and a polar Dirichlet twist. [Booker's theorem and equations (18)–(22)](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n3-p11.pdf) apply to each fixed twist taken as base, since twisting back and then by the polar character supplies its own polar twist. Use primitive local functions throughout. For poles of this base alone put $\beta=\Re\rho$, $b=\sup\beta$, $X=1+|\Im\rho|$, $M=\max(4,\log X)$, $J_\rho=\sum_{j\ge1} M^{j-1}|c_{\rho,-j}|$. The conclusion for either height sign separately and any $\eta>0$ is
$$
 \sum_{\pm\Im\rho\ge2}X^{\beta+1/2-b+\eta}J_\rho=\infty .
$$

For the positive sign take $\gamma_a=\pi^{-s}\Gamma((s+a)/2)^2$, scalar parity $a=0,1$, and kernel $\gamma_a(s)(s-1/2)^{2-a}\exp(i(\pi/2-\delta)(1/2-s))$. Stirling on radius $1/M$ costs $\ll X^{\beta+1}e^{-\delta|\Im\rho|}$ since $X^{1/M}\le e$. Cauchy on the kernel gives exactly the weight $J_\rho$, without a hidden constant raised to the pole order. For fixed $\delta>0$ close only above a regular fixed height between two and three. Local $O(\log T)$ Hecke zero counts allow avoidance at distance $\gg1/\log^2 T$ on selected horizontal segments. Integrating the local logarithmic derivatives from the region of absolute convergence bounds the quotient there by $\exp(O(\log^2 T))$, killed by the angular decay. To recover both full vertical integrals add the omitted portions, uniformly $O(1)$ by opposite exponential decay. No opposite-side absolute residue sum is used.

For completeness let $x=2\sin(\delta/2)$. The two leading gamma coefficients at $m=2$ are $b_2=2^{-a}\sqrt{8\pi}$ and $b_1/b_2=-9/8$ by duplication and the first Stirling correction. With additive argument 1 the direct series is $L$, the reciprocal term uses $-1/N$ and the dual representation. The zeroth paired difference multiplies $(2\pi)^{-s}\Gamma(s+3/2)x^{-s-3/2}$. A pole of that difference at real part $\beta_0>0$ precludes an $O(x^{-3/2-\beta_0+\epsilon})$ bound by forward Mellin transformation. The other terms cost $O(x^{-3/2-\epsilon'})$ on $1+\epsilon'$. In the entire-difference case shift that difference left using finite order and strip bounds. The first sine coefficient is
$$
 (2\pi)^{-s}\Gamma(s+1/2)
 [b_1-(b_2/2)(s+1/2)(s-5/2)]
 =-(b_2/2)(2\pi)^{-s}\Gamma(s+1/2)(s-1)^2 .
$$
This misses no strip pole. Its power is $x^{-s-1/2}$, with remaining error $O(x^{-1/2-\epsilon'})$. Finite weighted sum would give $O(\delta^{-b-1/2+\eta})$ by taking the supremum against the exponential. In the first case use $b\le1$. In the second choose $\beta>b-\eta/4$ and take the Mellin losses smaller than $\eta/4$ and the positive pole real part as needed. Both contradict the bound for sufficiently small $\eta$, hence for every $\eta>0$ by monotonicity. Apply the same argument to the conjugate representation for the negative sign, including complex twists. The uniform-weight divergence follows from $\beta\le b$, and the $X^{3/2+\eta}J_\rho$ limsup is infinite by the $O(T\log T)$ pole count with exponent $\eta/2$.

For the common quotient, even the simple-zero formula involves $F_{12}(\rho)/H_{10}'(\rho)$. Multiplicity $r$ requires inversion of the first $r$ Taylor coefficients after stripping $(s-\rho)^r$. With a hypothetical simple reciprocal bound $X^A$, convexity and counting give the sharp-weight dyadic envelope $T^{A+15/2-b-5\beta_0+\eta+\epsilon}\log T$ for $\beta\ge\beta_0$. At $\beta_0=1/2,b=1$ its summability needs $A<-4-\eta$ (uniform weight $A<-9/2-\eta$). Cauchy already forces $A\ge-5/2$ on any unbounded such set. These exponents concern **that envelope**. A simultaneous numerator/denominator jet bound on the actual polar set is the promotion gate. The one-sided result does not supply such an upper bound and does not supersede the [moving-angle argument](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L182-L251).

### 9. Remaining promotion gates

* **A14.** The exact identity $\log\lambda_m/m=h(u_n)-D_{F_n}+E_m/m$ requires a uniform estimate of this whole sum with arbitrarily small height slope. Even the sharp depth-two absorption leaves the first two terms. In depth three the displayed lower family does not give the optimum, and it does not establish the absolute inequality on the two-point test.
* **M10.** The chosen-form estimate requires $h_F(K_f)\ge h_F(J)-(1+\varepsilon)\log N/2-O_\varepsilon(1)$ for that precise kernel. Bost's general lower bound gives only $m_f\le4\pi^2(2\pi^2)^{g-1}e^{2h_F(J)}\|f\|^2$ in the stated period normalization. The exceptional dimension bound permits every selected bad rational line to hide in the tail.
* **E13–E14.** Actual global realization, a signed finite Gram and sublinear random trace do not establish genuine expanding-window cusp cancellation. Promotion needs the precise growing block, normalization, all cross terms, and an asymptotic estimate or the genuine trace integral bound. A scalar Taylor radius does not control a sequence of smallest singular values.
* **U4.** In the real-direction shell test first send $t$ to infinity at fixed cutoff, then the cutoff to infinity. Rounding $Rv$ produces length at most $R+\sqrt r/2$. For a strict radius $R>\sqrt r$ round $(R-\sqrt r/2)v$ instead, giving error at most $2\sqrt r\|A\|/R$ on the unsquared singular value. One needs computable entries, a certified discrete image for the lattice test, and an actual integral basis. Abstract torsion-freeness alone allows $\mathbf Q$ over $\mathbf Z$. For projections a rational kernel suffices for discreteness, a rational target alone does not. For instance the Gram with rows $(1,\alpha),(\alpha,1+\alpha^2)$ projects onto the first coordinate with image $\mathbf Z+\alpha\mathbf Z$. The missing acceptance test is a quantitative bound in the required direction for each actual comparison, preserving global realization, marked geometry and the cotangent map. A Frobenius power in characteristic $p$ has zero differential.

## HUNCHES & UNEXPLORED BRIDGES

none

## FAILED / REFUTED / NEGATIVE REGISTER

### Proposed rows for [ACTIVE_ERRATA.md](ACTIVE_ERRATA.md)

These are proposed ledger rows for the coordinator. This audit makes no tracked changes.

| Source | Failed claim or scope issue | Verdict | Replacement | Evidence |
|---|---|---|---|---|
| Coach 1 / BIG7 A4, A8 | Global optimality of the depth-two canonical line, or sharpness of $1/30$ | REFUTED | Keep the restricted-family result. Sector one beats the line at $(11,23,34)$. Both optimal octic coefficients are $1/31$. | §2 |
| BIG7 C7 | One $U_2$ always suffices, or the two displayed operators at 110 are identical | REFUTED / QUALIFIED | Use $U_2^2$. Distinguish the shortened $U_2^2 U_5$ from universal $U_2^2 U_5U_{11}$. The degree-four form has $a_{11}=-1$. Both clear. | §4, level 110 |
| Coach 1 / BIG7 E4 | Linear expectation gives almost-sure trace failure | REFUTED | All-squarefree shell repairs the expectation. Almost surely the independent ensemble passes the weak trace test but has infinite total energy. | §5 |
| BIG7 CC8 | Literal $1/2$ tilt bound at the finitely many small primes | QUALIFIED | At $p=2,a_p=1,t=0$ the parameter is $6\sqrt2/11>1/2$. Even the actual $a_2=1-\varphi$ gives magnitude above $1/2$. Keep a separate uniform bound strictly below one there. | §5.2 |
| BIG7 U4–U5 | Formal duality and volume suffice for quantitative uniform control | BARRIER | $\operatorname{diag}(\epsilon,\epsilon^{-1})\mathbf Z^2$ has volume one and minimum $\epsilon$ for $0<\epsilon<1$. Retain gluing and actual comparisons. | `6, 9 |

**Scope of the corrections.** [Coach 1 §1](../coach_reviews/review_01_carbon_20261212.md#L11-L39) has a restricted lower family. Its global reading fails, while the [repaired family calculation](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L50-L64) survives. The [earlier wild audit](../persistent/astra63_phase2_unified_lab/ROUND3_REPORT.md#L41-L67) at `af0a62b` concerns $a=16$, $v_2(ac)=4$ and the negative starting parameter. The extra $2^{27},2^{28},2^{31}$ divisibilities of its rational witness remain in force. No odd-valuation monomial basis is asserted on that slice. The [archimedean half-factor correction](ACTIVE_ERRATA.md#L20-L21) is also untouched. The present eight-sector identity derives directly from the reciprocal equation.

[Coach 1 §3.1](../coach_reviews/review_01_carbon_20261212.md#L90-L98) explicitly asserts positive expectation. That conclusion survives after replacing the prime-only proof. The stronger almost-sure inference is the rejected target. For the genuine coefficient sequence the diagonal limit $C/(16\pi)$ still demands integrated off-diagonal $-CX/(16\pi)+o(X)$. The random theorem leaves exceptional deterministic sign constructions, including the [balanced thin relabeling](astra63_w20_r3_t1mult_modular_covering_and_deg10_41959.md), intact. Almost every independent assignment fails finite global realizability by countability and infinitely many prescribed signs at split primes. This distinguishes two separate rejection tests.

## DO-NOT-REDO & KILL CRITERIA

* IF a canonical-line proof drops nonzero octic sectors THEN test $(11,23,34)$ before using it.
* IF a depth-three upper slope at power $m$ is below $2/(464m+5)$ THEN reject it against §3.3. Keep the discriminant normalization fixed.
* IF all-cusps improvement is inferred solely from the full index THEN project $O_N^2$ first and stop that argument.
* IF a random-sign argument uses only first moments to force typical failure THEN reject it by the biased mass calculation.
* IF a residue bound uses only separate convexity estimates THEN require the inverse-jet step before reuse.
* IF a heat calculation discards the kernel, a linked coset or same-prime off-diagonals THEN reject that comparison.

**Gate C remains 0/6.** No universal statement in ABC, AXD, ERH, ARTIN, DED or GEOM has been established. The next mathematical test is independent review of the class norm and large-square determinant in §3, especially the weighted two-chart count.


Embedded report and inbox hashes use the Markdown bytes with only the two Markdown digest values in the record zeroed to 64 digits. The verifier hash is literal. The handback gives all three literal file hashes.

```yaml
completion_record:
  proved: "Sharp depth-two octic coefficient 1/31. For every fixed positive integer m a depth-three family has full E_m/m at least D/(232m+3) minus a bounded term. Exact-new images coincide at squarefree level. Prime-level dimension-weighted actual response minima have geometric mean at least N^(-2/3-o(1)). Independent prime signs on a fixed irreducible finite-image determinant-one doublet satisfy sublinear trace energy almost surely."
  open_assumptions: "Absolute height control, a lower bound for the selected complement height, and genuine expanding-window signed cancellation remain open. Booker divergence uses a polar twist."
  hunches: "none"
  refuted: "Global canonical-line optimality, optimality of 1/30, universal one-step dyadic clearing, typical trace failure from linear expectation, and volume-only uniform repulsion."
  do_not_redo: "IF a proposed upper slope at power 16 is below 2/7429 THEN test the weighted quartic family. IF an index alone is offered as exact-new gain THEN apply the squared clearing operator."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — A linear obstruction replaces logarithmic depth-three growth. Independent signs separate sublinear energy from finite total energy."
  audit_needed: "Independent review of the new direct norm descent and the weighted two-chart large-square estimate in section 3."
  next_attack: "Check the determinant savings and oriented ideal exponents jointly on the depth-three construction at power 16."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r6_big7_duality_1_31_and_rtrace_audit.md 07b29a56d846417d5ff6bae03cd9be1e8dc1030add1721c8f2540484ba4ae3ed"
    verifier: "attacks/checks/astra63_w20_r6_big7_audit_check.py fe8770b9d100b182c05d547bee107ca34ac8717efe2d6c9a2055c9e967b3ba62"
    inbox: "wiki/inbox/20261212-220200_astra63-lane3_r6-big7-audit_b7e6.md 4fe78a6cd6420c40d7a0bc80b553268bf020760e879daf02fbff338e8a437690"
```
