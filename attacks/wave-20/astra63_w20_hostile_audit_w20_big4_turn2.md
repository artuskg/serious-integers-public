# W20-BIG4-TURN2 · Hostile first pass, exact primitive height and full Laurent exclusion

**Stage B · Astra 6.3 · 12 December 2026 · Gate C 0/6.** The formal primitive interval collapses to **89,478,486**. The Laurent obstruction survives scrutiny and extends to any prime nongap. At 53,130 the integral packet argument works, with the stronger directed bound **$m_f<10^{188}$**. At 330 the Sturm height remains **7 or 8** even though all 79 homogeneous directions now have a height-two frame.

### Custody and reading key

I used the 23 read-only collected files under `private-response-archive/6b1cec63-2b34-83ec-95a8-ce94a7a7d8aa/`. Local and AWS inventories agree, SHA-256 `dc2003078c1443a9b9a553b1e8da038569dce667c09066ffe2ed505709e8b4df` over sorted digest, two spaces, filename and LF. References **T**, **R** and **S** below are line numbers in `response_turn2.md` (62,129 bytes), `W20-BIG4-TURN2_REPORT.md` and `W20-BIG4-TURN2_VERIFICATION_SOURCEBOOK.md`. **V** is the [standalone AWS verifier](../checks/astra63_w20_big4_turn2_audit_check.py). Functions name the executable evidence. The initial repository pin was `f9a5b91f16b2403dc784a0f9123645904a1f2475`. Independent comparisons use their own historical commits. No Lean build or `.lake` access.

**QUALIFIED archive custody.** During Chrome collection `W20-BIG4-TURN2_certificate.zip` hit `ERR_BLOCKED_BY_CLIENT`. Its advertised 129,130,961 bytes and SHA-256 `d6b5d4d915a94dda1e384b50181712bb1da9f0423141c91351ea42c2e058a2b9` remain unverified. The preview of `W20-BIG4-TURN2_FINAL_AUDIT.md` failed to load. `DOUBLE_BUILD_AND_MANIFEST_RECEIPT.json` and `finalize_turn2.py` are also absent. Exactly eight of twelve detached custody entries were present and matched length and SHA-256, including these three recovered byte-for-byte.

| File | Bytes | SHA-256 |
|---|---:|---|
| `verify_turn2.py` | 10,452 | `208181d8ca4249018dd546319e6d3aee12e18c7cc2f99177db2f7827a70d34cb` |
| R | 1,570,319 | `c8ec0b5865d0d73ff0c13af9792e94c0617ccf9bdee6532f14a0b259a98ccda7` |
| S | 1,228,250 | `fd0c63812f05c99f6075ce33e3890d30b0d667834a32dd82ccbb357465c4a3e4` |

R contains S and the verifier text verbatim up to trailing whitespace. Matching these three published digests establishes their identity. No inference to the bytes inside the missing ZIP is used. The log pair and gate attestations are supplied evidence. The independent checks and their limitations appear below.

### Claim register · T 79–105

**20 VERIFIED, 4 QUALIFIED, 1 REFUTED.** A verdict applies to the precise mathematical assertion in that row. All missing native files retain the separate QUALIFIED custody verdict. PROVED-FULL denotes a paper argument using the classical inputs named below. EXACT-COMPUTED denotes finite identities with exact arithmetic. No claim is Lean-certified.

| ID | Verdict | Adjudicated scope and binding |
|---|---|---|
| R01 | VERIFIED | Mandatory-head sparse extraction, real LP only, §1A |
| R02 | QUALIFIED | Supplied stronger analytic prefix estimate. Its use in the implication is valid, §2 |
| R03 | VERIFIED | Quotient-polar sequence and affine phase, §1A |
| R04 | VERIFIED | Independent deleted-polar lower bound implies degree bound, §1A |
| R05 | VERIFIED | Integral sign packet, all compatible old factors, §1B |
| R06 | VERIFIED | Cap-one span lower bounds for the full kernel, §1B |
| R07 | VERIFIED | Recomputed 126 full-space rational LPs and response ideals, §1C |
| R08 | VERIFIED | Physical primitive selectors including the three all-wide cap-one claims, the two high one-wide cap-two bounds and 330 Sturm upper, §1C. Other native search files remain qualified |
| R09 | VERIFIED | Fixed 210, Sturm 330 and fixed 330 target 2 polar statements, §1C |
| R10 | VERIFIED | Divergence at 37 on the specified four-column supports, §1D |
| R11 | REFUTED | Universal fixed-width spanning by individually eligible eta quotients. The counterexample and counts are verified, §§1E, 4 |
| R12 | VERIFIED | Individual eta frame height obstruction, §1E |
| R13 | VERIFIED | Saturated fixed-window kernels on 210, 330 and 690, §1E |
| R14 | VERIFIED | Squarefree composite field generation, monic tail, §1E |
| R15 | VERIFIED | Exact defect for the chosen pair, §1E |
| R16 | VERIFIED | Padding implication and separate rational scalar ceiling with their guards, §1F |
| R17 | VERIFIED | Finite split order, real and integral invariants, §1G |
| R18 | VERIFIED | Regenerated prime certificate and coefficient stream, §1I |
| R19 | VERIFIED | Complete same-index Atkin subgroup test, §1I |
| R20 | VERIFIED | Seven specific squarefree row filters and budgets, §1I |
| R21 | QUALIFIED | Unrestricted affine existence at 53,130 unresolved, §2 |
| R22 | QUALIFIED | Universal polynomial degree and all six anchors open, §2 |
| R23 | VERIFIED | Full-space scalar $T_2$ and full Laurent lift force $g\le1$, §1H |
| R24 | VERIFIED | Both old bounds by replacement witnesses. New exact primitive minimum, §1G |
| R25 | QUALIFIED | General high-height ring-lift question open. New prime-nongap exclusion in §1H |

## 1. LOAD-BEARING PROVED

### 1A. Retaining a head, quotient duality and the affine class

**R01 · PROVED-FULL [theorem | independent_audit | universal].** R 676–724, S 1431–1494. For a real complement matrix $C$ of rank $d$ on $M$ coordinates and target $a$, write $D(S)=\max\{a_Su:C_Su=0,\ |u|_\infty\le1\}$. Given $B<M$ mandatory positions and $B+d\le L\le M$, some support of size $L$ containing them retains at least $(L-B-d)/(M-B)$ of the full optimum. Fix the signs of a full maximizer, impose a tail $\ell^1$ budget $b=L-B-d$ in that orthant and scale the maximizer by $b/(M-B)$. At an optimum vertex at most $d+1$ variables are fractional, since any more permit a two-sided perturbation preserving the equations and the budget. A fractional tail leaves at most $b-1$ unit tail entries by integrality of $b$. Otherwise there are at most $b$. Pad by zeros. A rational optimizer can still have a large denominator.

**R03 · PROVED-FULL [theorem | independent_audit | universal].** R 1063–1121, 1205–1244, S 2445–2606. For rational row space $V$, $a\in\mathbb Z^M\setminus V$, put $U=V+\mathbb Ra$, $\Lambda=V^\perp\cap\mathbb Z^M$, $\Lambda_0=U^\perp\cap\mathbb Z^M$, $a\Lambda=r\mathbb Z$, $r>0$. The norm dual to the sup section is distance in $\ell^1$ modulo the row space by Hahn–Banach. Saturation extends each integral functional to an integer ambient functional. Dualizing the split abelian sequence from $a/r$ gives
$$0\longrightarrow\mathbb Z(a|_\Lambda/r)\longrightarrow\Lambda^*\longrightarrow\Lambda_0^*\longrightarrow0.$$
Restriction contracts. Its kernel generator has norm $D/r$ with $D=\operatorname{dist}_1(a,V)$. A nonzero coordinate functional has norm at most 1. Hence
$$\min(\lambda_{\rm full},D/r)\le\lambda_{\rm del}\le\min(1,D/r),$$
taking the empty minimum as infinity. There is no need for $a/r$ itself to be an integer ambient vector.

For $aw=r$ with $w\in\Lambda$ and a real $x_*\in V^\perp$ attaining $ax_*=r$, $\|x_*\|_\infty=r/D$, the exact fiber height is
$$\kappa(q)=\min_{v\in\Lambda_0}\|qx_*+q(w-x_*)+v\|_\infty.$$
The phase $w-x_*$ modulo $\Lambda_0$ matters. The primitive height is $\kappa(1)$, while $t=\min_{q\ne0}\kappa(q)$. The primitive upper estimate adds the phase distance to $r/D$ by the triangle inequality.

**R04 · PROVED-FULL [implication | independent_audit | class].** R 1122–1145. With modular divisibility $m_f\mid r$, mass $S=\|a\|_1$, and an independently proved $\lambda_{\rm del}\ge\delta>0$, the kernel generator gives $m_f\le r\le D/\delta\le S/\delta$. Substituting a desired upper bound on $r$ to obtain $\delta$ would be circular.

### 1B. Degree without a degree input and the homogeneous count

**R05 · PROVED-FULL [theorem | independent_audit | class] and EXACT-COMPUTED [theorem | independent_audit | instance].** T 632–704, R 885–1031, S 2192–2444, 8499–8609, V `arithmetic`. Work on a squarefree weight-two Jacobian with rational newform and optimal quotient $\pi:J\to E$, dual inclusion $i$, $\pi i=[m_f]$. If an integral endomorphism realizes $q e_f$ with $e_f=i\pi/m_f$, then it kills the connected kernel of $\pi$ and has image in $iE$. It descends to $E$ as the rational scalar $q/m_f$, necessarily an integer. This proves the divisor claim before estimating $q$. Faithfulness on differentials in characteristic zero permits the operator calculation.

For $\epsilon_p=-a_p(f)$, apply $\prod_{p\mid N}(1+\epsilon_p W_p)$ first, at full cost $c=2^{\omega(N)}$. It kills incompatible signs. On a raising pair $(h,p h(pz))$ the right-action matrices are
$$U=\begin{pmatrix}a_p(h)&-1\\p&0\end{pmatrix},\quad W=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad U+WUW=a_p(h)I+(p-1)W.$$
The transpose convention gives the same sum. Each missing prime contributes one specified sign line in a two-dimensional factor. Hence only one line per embedding survives across the entire old multiplicity space. At the least missing prime $p$, the displayed sum acts by $a_p(h)+\epsilon_p(p-1)$ there, and by $-2\epsilon_p$ on $f$. The difference cannot vanish under any embedding since $p+1>2\sqrt p$. The monic field norm polynomial kills this packet, with absolute cost at most $(p+1+2\sqrt p)^{[K_h:\mathbb Q]}$. All operators preserve the selected lines. No commuting of $U_p$ past its own $W_p$ was assumed.

In the full sign space every differential has the same order at each of the $c$ cusps by transitivity. A nonzero one has first nonzero coefficient by $L=\lfloor(2g-2)/c\rfloor+1$. Two distinct same-sign full-level normalized newforms therefore differ at some good prime $\le L$, by equal bad values, multiplicativity and Euler recurrences. A difference from rational $a_p(f)$ remains nonzero at every embedding. Use one good-prime norm polynomial per competing orbit. The composite with the integral sign operator is $q e_f$ with $q\ne0$. This deals with bad primes and every old degeneracy.

V independently recomputes the conductor and $a_p$ by PARI `ellglobalred` and `ellap` on $[1,-24117218,0,145410048000000,0]$. It uses `qfbclassno` in the corrected Martin weight-two trace formula of R 989–1000. For $Q>2$ the fixed count is $h(-4Q)$ plus, when $Q\equiv3\bmod4$, $h(-Q)$ with multiplier 3 only for $2\mid N/Q$ and $Q>3$, all times $\prod_{p\mid N/Q,\ p>2}(1+(-Q/p))$. At 2 use both discriminants $-8,-4$ with their splitting products. Average $1-F/2$ for nonidentity terms and genus for the identity against the restricted character at **every** sublevel, then subtract compatible primitive dimensions at proper divisors. The source checks also enumerate reduced forms and compare small-level operators.

At 53,130 this gives $g=13793$, signs $(-,+,-,+,+,-)$ in increasing prime order, full sign dimension 210, primitive dimension 14, $L=432$. The old weights for $2,3,5,7,11,23$ are $137,38,10,8,2,1$. Thus $196+13=209$ norm degrees replace the unrefined $13792$. The maximal good integer envelope is 81 at $p=419$, $a_p=40$. In particular
$$m_f\le64\cdot81^{13}\cdot6^{137}\cdot8^{38}\cdot11^{10}\cdot14^8\cdot19^2\cdot34<10^{192}.$$
**Tightening.** Replace every separate ceiling on $2\sqrt p$ by $(1+\lfloor\sqrt{4p\,10^{16}}\rfloor)/10^8$, take the maximum good sum with $|a_p|$, then raise to 13 and multiply the old factors and 64. Exact rational arithmetic gives $<8.35\cdot10^{187}<10^{188}$. The much smaller supplied benchmark degree never enters this argument. Dropping the sign scalar, retaining only new competitors or omitting the last old factor fails V's checks.

**R06 · PROVED-FULL [theorem | independent_audit | class].** R 1337–1375, 1452–1489, 1588–1674. Take the integral coefficient map over all primitive embeddings and old dilations with positive trace metric. The image covolume is at least one by its integral Gram determinant. The full kernel covolume is the product of singular values divided by the image covolume, by projecting a completed lattice basis. Use unscaled old forms at infinity or $t h(tz)$ at all cusps, where each $W_Q$ signed-permutes the rows. For a block of length $b$ the sum of squares per normalized row is at most $b^2 H_b^3$ by Deligne and $\tau^2\le d_4$, summing the divisor convolution, with $H_b$ harmonic. The dilation factor cancels the shorter length. For full rank $g$, AM–GM bounds the covolume by $(\sum b^2H_b^3)^{g/2}$. Vaaler's central cube section estimate and Minkowski II bound the product of integral sup minima by that covolume. Every minimum above one costs at least a factor two. The source's integer comparisons give at least **1,612,678** and **5,847,661** independent cap-one relations for one-cusp and all-cusps Window 1 respectively. They all have zero response.


### 1C. Rebuilding the nine full spaces, including all oldforms

**R07 · EXACT-COMPUTED [theorem | independent_audit | finite_test].** R 1718–1813, V `make_forms`, `modular`, `exact_lp`, `check_lp`, `response_gcd`, `supplements`, `adapted`. At every divisor $d$ PARI `mfinit([d,2],0)` and `mfsplit` give the new packets. Expand each normalized eigenvector over a rational power basis, clearing nonconstant component denominators, and include **every** $t h(tz)$ for $t\mid N/d$. Total dimensions are $3,5,9,9,15,41,65,137,137$ in table order. Exact Sturm rank is required for each. For $Q\mid N$, let $u=\gcd(Q,N/d)$. The dilation becomes $tu/\gcd(t,u)^2$, multiplied by the primitive signs at $\gcd(Q,d)$. This follows by conjugating the determinant-$p$ slash operator on the normalized pair at each raising prime (R 1588–1619). The resulting signed permutations also pass the Sturm matrix tests. Removing a single rational full-level new row leaves the entire Petersson complement by newform orthogonality. Rational changes of basis on that complement preserve the physical equations. Independent PARI `ellan` checks match the specified Frey models through 288 for 690 and 714. The regenerated eta/curve path agrees on all 54 small LPs, and separately checks modular provenance at 210 and 330.

Rows in the table use zero-based lexicographic rational new-target indices. Put $B=\psi(N)/6$, $M=\lceil N^{4/3}\rceil$, $H=\lceil N^{3/2}\rceil$, $L=\lceil N^{5/4}\rceil$. Columns give **floors** of the exact optima. A dagger marks integral values. The six sets use prefixes of lengths $B,\max(2B,4g),M$, cusp lengths $\lfloor Q/3\rfloor,\lfloor MQ/N\rfloor$, and the first $B$ plus the $L-B$ largest absolute target values through $H$ with smaller index first on ties. The same $r$ was recomputed on each of the six.

| N | j | r | Sturm | literal | wide | fixed | all wide | greedy |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|30|0|2|12†|39†|273†|20†|504†|453|
|42|0|4|19|57|576†|36|1025|1030|
|66|0|4|27|106|1313†|43|2260†|2497|
|66|1|4|34†|119|1519|56†|2637|2803|
|66|2|20|36|109|1572|69|2685|2986|
|70|0|4|28†|93†|1341†|51|2116†|2751|
|110|0|28|62|193|4372|102|6761|8576|
|110|1|20|48†|174|4222|94|6506|8373|
|110|2|4|34|151|3620|69|5608|6830|
|210|0|16|192|671|13210|222|25011|28731|
|210|1|96|167|668|12239|198|23386|28094|
|210|2|32|174|669|13111|185|24781|27280|
|210|3|48|190|576|11737|177|22308|26590|
|210|4|128|170|642|12731|232|24254|27776|
|330|0|160|260|1061|27773|333|51042|68700|
|330|1|64|289|1338|33250|417|61204|82499|
|330|2|2240|324|1259|33885|442|62408|79406|
|330|3|192|272|1103|28438|407|52206|71855|
|330|4|32|242|920|24736|300|44961|62771|
|690|7|1792|668|2777|120903†|907|215892†|346440|
|714|5|3840|770|3005|148202|981|258794|393476|

HiGHS identifies a basis. FLINT solves it and its transpose over $\mathbb Q$. Each saved certificate has integer numerator vectors $u,v$ and positive denominators $d,e$. In physical coordinates require $\|u\|_\infty\le d$, $Cu=0$, $au=dD$ and $\|ea-vC\|_1=eD$. Weak duality gives equality. For the full matrix $F$, take a column lattice basis from a generating block, then require **every** column to lie in it by exact inversion. The denominator of the target coordinate line in that lattice is $r$. On Sturm at the four larger levels V also gives $F=HZ$ and $ZV_0=I$ over integers, with primitive image coordinates and integral lifts for every rational target. The 18 extra high Sturm rows are separate from the 126.

**New reproducibility qualification [theorem | independent_audit | instance].** V `reserves`, R 1803–1813. Remove the least absolute primal residuals outside the head and add the largest unused residuals on target zeros. Resolve the LP from scratch. For $(690,64),(690,128),(714,128),(714,256)$ the exact floors are $349959,349714,396152,387969$ with masses $360913,355441,402140,389732$ and zero counts $137,201,148,276$. The first three improve distance and the fourth loses. The input optimum at 714 has only 135 independent unsaturated columns against 136 unknown primal coefficients. Move on their one-dimensional annihilator to the next residual zero and verify the same total norm exactly. The two optimal endpoints yield two 128-exchanges. **Replacing 11,613 by 16,678** changes the exact interval from $(396152,396153)$ to $(396155,396156)$ at the same size 3,691, mass, zero count and Sturm prefix. Both are independently certified. The published interval is realizable. Reconstructing a unique support from those statistics alone is impossible.

**R08 · EXACT-COMPUTED [theorem | independent_audit | finite_test].** V `selector`, `short_lift`, `adapted`, `comparison`, R 1721–1780, 1849–1872. For the three all-wide selectors take widths $(N/R)d$, $d\mid R$, initial length $\lfloor M/R\rfloor$, and the target Atkin sign times the same vector on each block. Expand by zero elsewhere. The one-wide filter instead uses $n\le M/R$, $\gcd(n,R)=1$, and $u_{dn}=a_d(f)v_n$. Distinct pairs give distinct indices by the gcd. The data in V are physical witnesses or their literal contracted vectors. Every lift is checked after expansion against $Fu=r e_k$.

| N, target | support | R | common length or inputs | physical nonzeros | full rows | response | cap |
|---|---|---:|---:|---:|---:|---:|---:|
|330, 2|all wide|6|380|172|65|2240|1|
|690, 7|all wide|30|203|296|137|1792|1|
|714, 5|all wide|42|151|1048|137|3840|1|
|690, 7|one wide|30|55|280|137|1792|2|
|714, 5|one wide|6|355|260|137|3840|2|

A positive integral height cannot beat one. Hence all three all-wide minima, primitive and nonzero, equal one. Both one-wide primitive intervals remain $[1,2]$. Physical perturbations and doubling the response failed all five checks.
The finite degree inference uses the stronger Turn-1 theorem (`W20-BIG4-6PRO_REPORT.md` 301–362). A mixed row gives $O_*v_\infty=q e_{f,*}v_\infty$ for the integral cusp tangent, by the first coefficient pairing. It need not realize a scalar endomorphism. For every prime, the right side equals $(q c_\pi/m_f)i_*v_E$ for a primitive Néron tangent. The smooth cusp, semistable Manin constant $\pm1$ and saturated dual Lie image, including at 2, are the external Česnavičius inputs specified there. Integrality then gives $m_f\mid q$. Thus the three finite upper bounds 2240, 1792 and 3840 are valid. Here they also follow from separate one-cusp lifts, using commutativity in the pure Hecke algebra.

**Further finite improvements [theorem | independent_audit | finite_test].** Direct physical Sturm lifts at 210 have heights $(1,2,1,1,2)$ and the fixed lifts $(1,2,1,1,1)$ in target order. In particular targets 0 and 3 now have primitive height one on all six supports. Transport the Sturm vector to width $N$ by its eigen-sign for all-wide and zero-pad it on the other supersets. The fixed vector is separate. The four other 330 Sturm lifts have cap two. The two high targets admit **Sturm** lifts of caps **9 and 13** at 690 and 714, giving intervals $[3,9]$ and $[5,13]$. V includes the integers themselves. LLL/BKZ and integer programming located candidates. All lower bounds come from exact inequalities. The adapted comparison certifies **77 primitive and 77 nonzero minima**, up from 67 primitive in R 1749–1754. The ten additions are four windows at target 0 and six at target 3 of level 210. Six core cells lack a short upper certificate in this comparison, four fixed at 330 and one fixed at each high level.

**R09 and the remaining Sturm gap · EXACT-COMPUTED [theorem | independent_audit | instance].** V `frame330`, `eta`, S 8114–8247, 9346–9475. At 330 target 2 the exact figures are
$$D=\frac{1942395770108724296240}{5992185623806478627},\qquad r=2240,\qquad \lceil r/D\rceil=7.$$
A fresh 144-vector has cap eight and the exact required response on all 65 rows. Clipping it to seven fails. Any cap at most eight has $8D<2r$, so a nonzero lift there must already be primitive. Both minima coincide and lie in $[7,8]$.

**Stronger homogeneous certificate [theorem | independent_audit | instance].** The unimodular completion of the reduced system has determinant of absolute value one, with the last 79 rows spanning the saturated kernel. Coordinate 33 has gcd two on those rows. Its half gives an integral nonzero functional of norm at most $1/2$. The submitted proof isolates a 77-row cap-two subframe and two more rows of cap at most three. Using two reduced bases and their signed pair sums gave 650 candidate short vectors, from which V certifies **79 independent cap-two relations** by exact rank and physical annihilation. Any integral functional shorter than $1/2$ vanishes on all 79, proving equality. Dropping a row loses rank. The source routines' fixed output field 77 counts their designated subframe, with no maximality proof. All four sign representatives of their last-pair test also fail integrality on this replacement frame.

All five primitive lifts have coordinate 33 even, so the half-coordinate extends on the deleted lattices. Apply §1A to obtain the deleted values in target order
$$\left(\tfrac12,\tfrac12,\tfrac{3468563875194150529}{23968742495225914508},\tfrac12,\tfrac12\right).$$
At 210 fixed, 147 independent cap-one relations force the full minimum one and all five $D/r>1$ force every deleted minimum one. At 330 fixed, a cap-four basis gives $\lambda_{\rm full}\ge1/4$, while target 2 has $442<D<443$ and $D/2240<1/4$, hence $\lambda_{\rm del}=D/2240$.

**Errata reconciliation.** `ACTIVE_ERRATA.md` line 12 and `a515b6f`, `astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md` 120–131 compare worst height quotients on specific cores. At 110 rank one, $R_1(A)^2=15/2>3929811/544574\ge R_1(X)^2$. At 330 rank 60 the all-cusps upper 2.3699 beats the infinity lower 2.4336. Different oldform indices matter. Neither equal response ideals nor the present polar calibrations imply monotonicity of that statistic.

### 1D. A genuine omission-of-Sturm example

**R10 · PROVED-FULL [counterexample | independent_audit | class].** R 1987–2115, S 8248–8348, 8888–8968. At conductor 37 the two curves $[0,0,1,-1,0]$, $[0,1,1,-23,-50]$ have distinct traces $-2,0$ at 2, common trace $-1$ at 7 and bad values $-1,+1$. They exhaust genus two. $T_2=-2e_f$ shows $m_f\mid2$ and degree one is impossible by genus. For $x_0=1,x_1=-1,x_{j+2}=-x_{j+1}-7x_j$, put $(x,y)=(x_j,x_{j+1})$. On $7^j,7^{j+1},37\cdot7^j,37\cdot7^{j+1}$ the rows are $(x,y,-x,-y)$ and $(x,y,x,y)$. Consecutive terms are coprime by recurrence and $x_j\equiv(-1)^j\bmod7$. Thus $D=2(|x|+|y|)$ by signs, $r=2$, $t=1$ by $(1,0,-1,0)$ and $\kappa^{(1)}=\min_{xv+yw=1}\max(|v|,|w|)$.

For fixed $v,w$, interpolate the companion matrix $A$ on each residue class modulo 480 using $A^{480}=I+5B$ by $|\mathrm{GL}_2(\mathbb F_5)|=480$. The binomial power series converges on $\mathbb Z_5$ since $v_5(k!)\le k/4$. Infinitely many zeros force identity on some residue class by Strassmann. The root ratio of $X^2+X+7$ has sum with its reciprocal $-13/7$, excluding a root of unity. The two 480th powers and 1 are therefore distinct. Vandermonde at three consecutive arguments contradicts the constant coefficient $-1$. Finitely many bounded pairs prove **divergence**. D and E also check $j=0,\ldots,128$ by exact Bézout intervals. This family omits the Sturm prefix.

### 1E. Individual eta quotients, saturated kernels and the ring defect

**R11 · EXACT-COMPUTED [counterexample | independent_audit | finite_test].** R 2305–2381, T 712–749, V `eta`. For squarefree $N$ the cusp matrix is $A=\bigotimes_{p\mid N}(\begin{smallmatrix}p&1\\1&p\end{smallmatrix})/24$. For weight-zero exponents $r$ set $u=r+\lceil24\kappa\rceil e_1$. Then $Au\ge0$ and $\|A^{-1}\|_1=24/\phi(N)$ imply $\|u\|_1\le\lceil24\kappa\rceil\psi(N)/\phi(N)$. For fixed prime count this gives a bounded count at fixed width. At $\kappa=1/3$ the shift is 8. For the last two levels the norm is below ten, so no negative entries are possible. Enumerate the 6,435 weak compositions of eight and impose both mod-24 relations and all prime parities. For $6p$ at $p=601$ the norm is at most 48. Each integral $B_6 x$ entry for either block is at most 288 in absolute value, so the inequalities decouple. For block sum $s$ the inverse bounds each entry between $-\lfloor3s/2\rfloor$ and $3s$. V joins independent residue histograms for $s,8-s$, with even $s$ for prime parity. Integral cusp orders implement the floor budgets exactly.

| N | total budget | relation dimension | eligible including 1 | deficit at least |
|---:|---:|---:|---:|---:|
|3606|2406|1807|1288|520|
|20677|7676|5759|123|5637|
|76751|27644|20735|45|20691|

The relation dimensions are $B-g$ by Riemann–Roch above $2g-2$. The constant has zero principal part. For $6p$, $p\ge593$ the same decoupling applies and the eight residue-class counts are $1288,1547,1600,1499,1560,1489,1522,1771$ in increasing unit classes modulo 24. Even their maximum is below the required dimension there.

**R12 · PROVED-FULL [theorem | independent_audit | class].** R 2673–2782. Write $d=2^{\omega(N)}$, $T=N/p_{\min}$, truncate cusp budgets at $T$ to form $D_s$, and let $\ell$ budgets exceed $T$. After Atkin transport at a longer pole, a primitive integral polar line has nonzero leading integer $b$ and subsequent coefficients $b c_n$ from the permuted Euler product. Every proper divisor $\delta$ occurs before the pole ends. In order, $c_\delta=-s_\delta+P_\delta(s_{<\delta})$. Thus height $K$ permits at most $2K+1$ choices per proper divisor, with the last exponent fixed by weight. The rank is at most $h^0(D_s)-1+\ell(2K+1)^{d-1}$. For fixed prime count and $\kappa\to\infty$, comparing with $B-g$ forces $K\gg_{\omega(N)}(\kappa N)^{1/(d-1)}$, exponent $4/21$ for three primes at Window 1. This restriction concerns individual lines.

**R13 · EXACT-COMPUTED [theorem | independent_audit | finite_test].** V `eta` decodes the three optimized payloads in S 3767–4034, 4297–4558, 4821–5082. Against separate PARI all-fixed matrices it verifies zero products, full nullities $147,219,435$ and unit determinant completions. This proves integral saturation. Heights are $3,4,15$ and half the maximal absolute coordinate sums give rounding radius upper bounds $18,48,1151/2$. Perturbing a relation at the first physical coordinate fails at every level. No claim of minimal radius follows.

**R14–R15 · PROVED-FULL [theorem | independent_audit | class].** R 3836–3968, 4044–4118, S 5083–5336, 5986–6065. For distinct primes $p<q$ dividing squarefree $N$, put $A=p(q-1)$, $B=q(p-1)$, $v=(p-1)(q-1)$, $d=\gcd(p-1,q-1)$, $h=12/\gcd(v,12)$. Solve $Ax+By=-v/2$ and $x+y+1=0\bmod h$. Indeed $\gcd(A,B)=d$ and $v/d$ is even. The step for $x+y$ is $(p-q)/d$. If 2 divides $h$, $p=2$ and this step is odd. If 3 divides $h$, the step is invertible modulo 3 when a prime is 3, otherwise both primes are $2\bmod3$ and the equation already gives the congruence. CRT suffices. The exponents $(-1,2x+1,2y+1,-1-2x-2y)$ at $1,p,q,pq$ have weight zero, weighted sum zero, reverse sum $-2v(x+y+1)$ divisible by 24 and even prime balances. Hence $F=1+z+O(z^2)$ in the integral Fourier parameter $z$.

With $s=2^{\omega(N)}$, the Delta exponents $\phi(N)-s(-1)^{\omega(N)-\omega(\delta)}\delta$ give equal positive orders $\lambda=\prod(p^2-1)$ away from infinity by tensor multiplication and sole pole $H=(s-1)\lambda$. The primitive ray may be rescaled subject to the eta congruences. Choose $b$ clearing the other cusps of $u^b F$. Then $w=u^b(F-1)$ is monic integral of sole pole $B'=bH-1$. Coprimality forces field degree one over $\mathbb Q(u,w)$, since the unique point above infinity is rational and the degree divides both orders. For $n\ge C=(H-1)(B'-1)$ choose $0\le j<H$ congruent to $-n\bmod H$. Then $(n-jB')/H\ge0$, and $u^{(n-jB')/H}w^j$ eliminates the leading term integrally. The separate eta summands can overshoot by $j$.

Since $w$ is regular over the finite $u$-line, it is integral over $\mathbb Q[u]$, of degree $H$. The basis $1,\ldots,w^{H-1}$ over this polynomial ring has distinct leading residues modulo $H$. The ring semigroup is exactly $\langle H,B'\rangle$. Comparing filtered dimensions with Riemann–Roch gives defect $C/2-g$. At 53,130 the chosen pair has $H=71850240$, $b=1$, $C=5162456772506882$, defect **2581228386239648**. Even the first positive order exceeds 1,997,346. This computes the defect of that subring only.


### 1F. Padding with the original prime values fixed

**R16 · PROVED-FULL [implication | independent_audit | class].** R 4253–4370, 4391–4431, S 1747–1952. Assume a split Gorenstein order of rank $r$ additively spanned by its natural prefix, good Euler recurrences with integral Ramanujan values, scalar $T_2$, $g\ge r$, $2g-1<2187$, $M\ge2g-1$, and rank $r$ on the first $g$ odds. Require $g-r$ distinct primes above both $2g-1$ and $\sqrt M$ through $M$ where the **original** prime column is zero. The odd Euler polynomials have distinct triangular leading monomials and degree at most six at 3 and four at primes $\ge5$. Interpolation on the Ramanujan grids spans all $g$ coordinates. Complete to a basis, copy the scalar at 2 and use the spare primes as separate new idempotents. Even columns depend on earlier ones. The gaps are the first $g$ odds, giving $\langle2,2g+1\rangle$ at the level of ranks. Subtracting dummy responses on the spare columns preserves both additive generation and the response ideal, so both heights can only increase.

Zero the spare rows of a right inverse $R$ first. With dummy matrix $B$ and spare injection $E$, the new inverse $Rx+E(y-BRx)$ costs at most $\max(\|R\|,1+\|BR\|)$. Quantitative preservation needs further control. Separately, for good 3, integral Ramanujan $a_3$, scalar $T_2$ and an actual numerical gap law through 2187 or globally, the Euler polynomial identity
$$P_7+4P_5+7P_3+6P_1=x(x^2-1)(x^2-4)(x^2-9)$$
forces the nonpivot 2187. With 2 this leaves at most 1093 gaps. It cannot be applied at bad 3 or to a shorter undeclared continuation.

### 1G. The split obstruction and an exact primitive minimum

**R17, R24 · EXACT-COMPUTED [theorem | independent_audit | instance].** T 446–583, R 4693–4979, 5147–5164, 5498–5602, V `formal_array` and `formal`. In the maximal split order $\mathbb Z^{282}$ the trace-dual lattice is itself, hence Gorenstein. Give 57 seed characters the prime columns $A=2I-S$ at the primes $211,\ldots,563$, with $S$ the first superdiagonal. The other 225 characters are indexed by the odd nonseed labels through 563. At odd nonseed prime $p$ use the node $(0,1,-1,2,-2,3)_{v_p(n)}$ on label $n$. Add distinct marker unit columns at the next 225 primes, 569 through 2203. All unspecified prime entries, including those at 2, are zero. Initialize $T_1=\mathbf1$, use multiplicativity and $T_{p^e}=T_p T_{p^{e-1}}-pT_{p^{e-2}}$. V recomputes the whole $282\times4096$ array and tests the integer prime inequalities $a_p^2\le4p$.

The absolute dummy determinant is $2^{61}3^{13}5$, the full odd determinant $2^{118}3^{13}5$. Every even term reduces to an earlier odd one. So the gaps are exactly $1,3,\ldots,563$ and the nongaps $\langle2,565\rangle$. Markers isolate the dummy factors. Modulo $A$ the functional $e_i\mapsto2^{57-i}\bmod 2^{57}$ is surjective and kills $A$. Its kernel is the image by the determinant, and $\mathbf1$ maps to $-1$. Thus column 1 completes integral generation by 2203. The real right inverse on the disjoint seed and marker blocks is $A^{-1}\oplus I$ with seed entries $2^{-(j-i+1)}$ for $j\ge i$. Its sup operator norm is one.

Write $N_0=2^{28}$. In the seed rows only squares and $p_js^2$ contribute, with weights $c_s=(-1)^{\Omega(s)}s$. Write $\tau=\sum c_s u_{s^2}$, $z_j=\sum c_s u_{p_js^2}$. The latter supports have zero dummy entries. For response $q e_{29}$ the seed equations and their integral solvability are
$$Az+\tau\mathbf1=q e_{29},\qquad \tau+N_0q\equiv0\pmod{2^{57}}.$$
Any integral aggregates satisfying this congruence lift without a height constraint by using position 1, seed primes and the unit markers. In particular $r=1$. For nonzero $\tau$, $|\tau|\ge N_0$ while the last row gives $|\tau|=2|z_{57}|\le6K$. Otherwise $2^{29}\mid q$ and $|z_{29}|=|q|/2\le6K$. At $q=2^{29}$ and $\tau=0$ use $z_j=2^{j-1}$ through row 29 and zero afterwards. Weights $1,-2,-3$ cover $[-6K,6K]$ by consecutive interval overlap for $K\ge1$. Therefore
$$t=\lceil N_0/6\rceil=44,739,243.$$

**New exact primitive witness.** The first dummy row is $\tau+u_{569}-2u_{2276}=0$. For $q=1$ this forces $3K\ge N_0$, hence $K\ge89,478,486$. Take $K$ equal to this lower bound. On nonseed supports first build $v$ with $\tau=N_0$, fixing $v_{569}=-K$, $v_{2276}=K-1$. These entries solve the exposed dummy equation since $3K-2=N_0$. Find interior coordinates for the square budget and other 224 dummy equations by a real box solve at $0.7K$. Round, repair the square sum at 1 and subtract the remaining dummy errors at their markers. V verifies exact integer cap and every entry of $Fv=(N_0\mathbf1,0)$. Negate $v$, solve the seed recurrence backwards at $(\tau,q)=(-N_0,1)$, distribute each aggregate on its disjoint orbit by nearest bounded integers in descending $s$, putting the remainder at $p_j$. V then requires all **282 original equations** and the exact maximum. Thus
$$\boxed{\kappa^{(1)}=89,478,486}.$$
The replacement `optimal.json` has SHA-256 `5d8f1a0d6bea015813aa50168ed3fa08b2c1b604d916bbe2b46434379fddf0b1` on the replayed stack. Removing the 569 entry, retaining seed primes alone and decreasing either proved minimum by one all fail. As a distinct control V constructs a second exposed rational point with deliberately chosen fractional square entries. The source rounding procedure gives **89,478,561** on all 282 rows. This demonstrates the old upper bound independently. It does **not** authenticate the original 4,090-nonzero vector of advertised digest `fa163518a39e656d93cc595bf89d4f402e4782b0f8051c912c091aafbd0e2a4e`.

**Distance and polar minima.** In the unit box $|\tau|\le3$ and $|q-(2-1/N_0)\tau|=2|z_{29}|\le12$. Scale the nonseed construction to $\tau=3$, setting the first marker pair to $(-1,1)$. For each of the four corners solve for $z$ and distribute $z_j$ with signed entries of magnitude $|z_j|/\sum_{p_js^2\le4096}|c_s|$. V certifies the box and full response exactly at all corners. Convexity gives the whole parallelogram. Consequently $D=18-3/2^{28}$ and $t/D>2^{20}$. A separate exact primal residual attains the same norm.

The matrix with rows $\tau$, the 57 aggregates and dummy rows minus $\tau$ has an identity submatrix at 1, the seed primes and the markers. Elimination gives a saturated common kernel of rank 3813, basis height 180 and maximum absolute coordinate sum 3135. A dual of norm below $1/180$ kills that basis by integrality. In the full kernel $q=0$, $\tau\in2^{57}\mathbb Z$, with real projected radius three. Hence $\lambda_{\rm full}=3/2^{57}$. In the deleted kernel an integral functional on the projected lattice has coefficients $(a/2^{57},b+a/2^{29})$. With $c=a+2^{29}b$ its norm on the parallelogram is
$$\frac{3|c-b|+6|c|}{2^{28}}.$$
The nonzero minimum occurs at $c=0$, $|b|=1$, so $\lambda_{\rm del}=3/2^{28}$. Both are below the common-kernel threshold. At $379\cdot383=145157$ the Euler product is $-2e_{29}$, dropping the **nonzero** height to one in the enlarged prefix.

### 1H. Keeping the regular Laurent tails

**R23 · PROVED-FULL [implication | independent_audit | class].** T 587–629, S 6326–6407, 7385–7461. Assume the full weight-two dictionary at a smooth point in characteristic zero. Finite $\sum c_n z^{-n}$ are principal parts of functions regular away from the point exactly when $\sum c_nT_n=0$. At the modular cusp this follows from residues and Riemann–Roch, using $a_1(T_n h)=a_n(h)$. Commutation of all Hecke $T_m$ identifies a vanishing first-coefficient functional of a Hecke combination with the zero operator by testing every Fourier coefficient. This includes the $U$ operators. At squarefree bad $p$, the new scalar is a unit and the raising block has determinant $p$, so $U_p$ is invertible over characteristic zero.

If $T_2=cI$ choose a lift $X=z^{-2}-cz^{-1}+b_1z+b_2z^2+\cdots$ by removing its constant. The square yields
$$-2cT_3+(c^2+c^3-e+2b_1)I=0,\qquad T_4=(c^2-e)I,$$
with $e=2$ at good 2 and zero at squarefree bad 2. For nonzero $c$ this forces scalar $T_3$. For $c=0$, invertibility excludes the bad case. The square forces $b_1=1$. The cube has polar terms $z^{-6}+3z^{-3}+3b_2z^{-2}+3b_3z^{-1}$, so $T_6=T_2T_3=0$ forces $T_3=-b_3 I$. The model's $T_3$ takes different values already on the labels 1 and 3, a contradiction. Discarding the regular tail would have incorrectly removed the forced $2b_1$ and $3b_1$ terms. The square **alone** at $c=0$ does not decide $T_3$.

In actual squarefree level, both 2 and 3 are then pole orders. Their semigroup has one gap, giving $g\le1$. If a rational elliptic newform exists, genus is one and its optimal quotient is an isomorphism, $m_f=1$. Scalarity must hold on the entire space. A chosen eigenline gives no such conclusion.

**New extension toward R25 · PROVED-FULL [implication | independent_audit | class].** Suppose the full dictionary holds, there are $g$ gaps, and the commuting operators satisfy the squarefree weight-two prime recurrences and coprime multiplication, with bad $U_p$ invertible. If a prime $p$ is a nongap, then
$$g\le(p-1)^2.$$
For scalar $T_p$ one has $g\le p(p-1)/2$. In particular dependence of $T_3$ on $I,T_2$ forces $g\le4$ **even for nonscalar $T_2$**.

If a smaller positive nongap exists, it is coprime to $p$, giving at most $(p-1)(p-2)/2$ gaps by the two-generator gap count. Assume then that $p$ is the first nongap, so the earlier operators are independent. Write $T_p=\sum_{i\le k}c_iT_i$ with $c_k\ne0$ when $T_p\ne0$. Lift $z^{-p}-\sum c_i z^{-i}$ with zero constant. In its square the leading $T_{2p}$ reduces to indices $\le2k$ by $T_2T_p$ and the prime recurrence, including the square case at 2. The next term is $-2c_k T_{p+k}$ with $p+k>2k$, and all others have lower index. Thus $p+k$ is a nongap coprime to $p$. The bound is $(p-1)(p+k-1)/2$, giving the assertions for $k\le p-1$ and for $k=1$.

If $T_p=0$, $p$ is good. Take $X=z^{-p}+\sum_{i>0}b_i z^i$. In $X^j$ for $2\le j\le p$, the first possible new nonmultiple terms are $j b_{(j-2)p+r}z^{-(p-r)}$ for $1\le r<p$. Indeed, by induction all earlier nonmultiple coefficients vanished. A product with a second regular term and one of the new indices has no pole, and multiples of $p$ alone stay multiples. Operators at positive multiples $mp$ with $m<p$ vanish. For $j<p$ independence kills every new coefficient. At $j=p$, $T_{p^2}=-pI$ forces $b_{(p-1)p-1}=1$ and kills the others. In $X^{p+1}$ the leading operator $T_{p(p+1)}$ vanishes. There is no $p^2$ pole since the constant was removed. All smaller multiple poles vanish in the dictionary, while the first surviving nonmultiple term has order $p+1$ and coefficient $p+1$. Thus $p+1$ is a nongap, giving $g\le p(p-1)/2$. V `tails` checks the forced terms and rejects omission at $p=2,3,5,7,11$. At 3 the test lift $z^{-3}+z^5$ gives polar parts $z^{-9}+3z^{-1}$ and $z^{-12}+4z^{-4}$. The induction supplies the general proof.

**Comparison with the two earlier arguments.** Coach #2 at `fbaaf80`, `attacks/coach_reviews/review_02_fable_20261212.md` 120–127 identifies $H^0(X_0(N)\setminus\{\infty\},\mathcal O)$ as the ring lift. We use precisely that weight-zero multiplication and its residues. Leading-term multiplication and additive gaps lose the regular terms in the zero-scalar case. No converse Krichever theorem is required. BIG2-T2 at `87051c9`, `astra63_w20_r5_big2_turn2_cstar_norm_and_descent_audit.md` 299–322 tests products of **differential rows** in $2K$, a distinct test. Its connected example passed additive gaps, yet rank 8191 exceeded 6141, with first excess at cutoff 6143 and the reported 6142 only a minor. Its nodal ring lift with denominator $(1-X)(1+2X)$ has the wrong quadratic term at 2 and fails the good Weil condition. Neither construction counters the squarefree Laurent argument.


### 1I. Exact benchmark data and restricted exclusions

**R18–R20 · EXACT-COMPUTED [theorem | independent_audit | finite_test].** T 876–957, S 7975–8052, 8349–8498, 8699–8887, 9476 onward. V `points` regenerated the good-prime records from Turn 1's deterministic generator in 25 checkpoint shards. The rebuilt gzip SHA-256 is `d513fd732e6d13c111e9250c36617bf9ae010edc23053f2467324d907d83cf06`, matching the published digest. E separately verifies the curve and orders using short-Weierstrass projective arithmetic, Hasse and CRT, then reconstructs via exact prime valuations. There are 803,138 good primes through 12,246,437 and 805,242 point-order certificates. The little-endian signed 32-bit coefficient stream including index zero has SHA-256 `96b73c0129a38669a351a5b51754cd4a80817cfc0674898cbbe4eaf12723ba02`. This verifies the regenerated data. V `mass_inputs` recomputes sums from that stream. The benchmark $m=1579253760$ is supplied throughout this section.

One-cusp and all-cusps Window 1 masses are 622,718,744 and 1,205,085,796, hence necessary caps three and two. Upper shell, Sturm plus upper shell and Sturm-retaining greedy masses are 898,447,720, 869,233,897 and 3,183,879,691. In a complete same-index subgroup orbit the usable length is bounded by its shortest cusp. V `mass_check` independently enumerates subspaces by adjoining cosets in $\mathbb F_2^6$ and partitions each into cosets in the ambient group. The 2,825 subgroups give 26,387 cosets in total. Maximal masses by rank 0 through 6 are
$$1205085796,\quad632815136,\quad206385248,\quad34491840,\quad3628960,\quad194432,\quad3392.$$
Twice the largest nontrivial value is below $m$. This kills that restricted cap-two ansatz.

For $R=1,2,3,6,30,42,210$, take coprime inputs through $\lfloor12246437/R\rfloor$. Close eligible head indices under multiplication by $d\mid R$, include the full 27,648 head, use descending $|a_n|$ with index tie-break for further complete orbits, fill to 806,631, and allow nonzero weights only on the chosen orbits. D and E verify filtered masses
$$3183879691,\quad2091255998,\quad1525358510,\quad964415828,\quad220479104,\quad139053048,\quad23017408.$$
At $R=6$ the 199,353 inputs cover disjoint four-entry groups. In each primitive block the coefficient at $dn$ for $n$ coprime to $R$ kills the incompatible native signs after signed summation. At a raising prime the two dilations restrict to proportional coefficient sequences on these base indices, contributing at most one direction per pair. Tensoring gives the sign-sector dimension upper bound 3448 by the trace calculation. This explains a rank bound for rows. The global operator $I+U_2$ on a trace-zero raising pair has determinant three and does not kill that oldspace. Since $m\le2S<2m$ for this filter and for unrestricted all-wide, a successful nonzero cap-two response must equal $\pm m$. Neither estimate supplies such a response.

### 1J. What executed and what the verifier rejects

**[theorem | independent_audit | finite_test]** V `custody`, `baseline`, `historical`, `attempt`, `replay`, `main`. The Turn-1 ZIP passed the external hash, 101-member inventory, all 100 checksum entries and deterministic rebuild. Both `verify.py --selftest` and `python -O` replay logs have SHA-256 `decae14e8dc196a086be1c7156d475861025fc33f6b305f2ade22e4f5b9c40d1`. All twelve Turn-1 audit scripts ran. The historical search programs are exploratory per the archive's `audits/READ_FIRST.md`. The Turn-2 source gate on the common Turn-1 TAR checked 41 unchanged Lean files and four ledger targets, with an added equality check on quote/range lengths. The TAR is 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Extracted and compiled **all 69** Python modules in S. On the initial 76 named checker entries, **59** ran successfully with available or regenerated data and generation flags, **48** of those gave exactly the logged stdout digests. Their nested control counters total **195 executions**, with overlap. The other 17 initial invocations hit absent inputs or incompatible regenerated schemas. V lists them explicitly in `WITHOUT_INPUT` and preserves the original failures in AWS logs. These numbers describe the baseline before the following additional replays.

* Rebuilt the five small spaces, normalized the triangular HNF in the exact primitive complement coordinates, then ran `D_linear_audit` and `D_affine_holes` on 54 windows and 108 integer selectors. The missing small polar files are excluded. At 30 all-wide the real optimum 504 contrasts with exact cap-one capacity 502. In greedy the distance $4986/11$ allows ideal multiple 452 while capacity is 450. Those capacity holes coexist with primitive height one.
* Ran the unused formal discovery checker `A_T1_lp_verify` on a separately constructed **seed 25** certificate, and the target-29 verifiers on their proper inputs. `A_composites` regenerated the source spaces through 330. `A_verify_composites` passed for the five smaller levels.
* V `adapted` writes separate PARI-basis inputs for the original Sturm surjectivity checker at 210, 330, 690 and 714, level-210 LP/selector/frame, level-330 LP/kernel/polar and partial-Atkin checks, high matrix-free LPs, filters and physical expansion checks. The generic 690 affine verifier receives the new Sturm lift in the literal prefix. The comparison script aggregates the new witnesses. These are additional adapted executions. They do not change the initial 59/76 count. The high modular provenance comes from PARI in place of unavailable high eta/curve seed records.


Across both paths, the set of successful Python entry-point filenames covers **69/69** extracted modules. This is a coverage statement by filename. Native input equality, invocation equality and checker output equality are separate tests. In particular the regenerated small HNF and polar inputs, the high-space matrices and the search results must be labeled as replacements.

**Resumption and environment.** Run `venv/bin/python -Bu audit.py` from `~/w20_big4_turn2_audit_ckpt/` on the existing worker, with V copied there as `audit.py`. The default immutable input is `~/w20_big4_turn2_input/`. Both paths are configurable. The environment used Python 3.12.3, PARI/GP 2.15.4, python-flint 0.9.0, SymPy 1.14.0, HiGHS 1.16.1, SciPy 1.18.1, NumPy 2.5.5, fpylll 0.6.4 and cysignals 1.12.6. The Spot replacement reused the surviving volume. Each stage atomically records its result and controls in `stages/`, with `progress.json` and `result.json`. PARI divisor files, individual LP vectors, point shards and checker logs support recovery. V checks stored primal/dual products and lattice containment, even on resume. Interpreter stdout can be reused by successful command and digest. The checkpoint is trusted working state, so use a fresh checkpoint for a clean-room rerun against independently supplied inputs.

**Final AWS result.** Exit 0, `INDEPENDENT_CHECKS_PASS_ARCHIVE_QUALIFIED`. All 37 stage digests checked against the saved progress file and the running verifier hash matched V. Result receipt SHA-256 `6750d3efbae24636edeb2e87318666351e10a5f243cb32b81f454998dde7677c`, progress SHA-256 `08489e100de616d417d674e5fc514d8d19652c4185a42fca194f7ef23256e3ce`. V rejected **356/356** individually named controls, zero false accepts. The breakdown is one missing-manifest guard, 252 altered physical/optimum checks on core LPs, 36 on the extra Sturm LPs, 11 on the five exchange certificates and their nonuniqueness, 10 on the five expanded selectors, 17 on additional short lifts, three on the 330 frame and clipping, seven on the formal model, five on tails, five on eta, five on degree bookkeeping and four on masses. These include logical decoys and boundary tests as well as mutated vectors. The 195 nested checker executions are a separate count. The checkpoint contains no `.lake` directory.

## 2. CONDITIONAL / PARTIAL / NUMERIC

* **R02 [implication | independent_audit | class].** T 187–200, R 748–764, `ef917bc:attacks/wave-20/astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md` 295–301. The analytic $D([1,M])\ge N^{9/4-o(1)}$ at $M=\lceil N^{3/2}\rceil$ was supplied. The older reference invokes a previous analytic argument. This audit does not independently establish it. Given it, the proved extraction loses $N^{1/4+o(1)}$ for $L=\lceil N^{5/4}\rceil$, leaving $N^{2-o(1)}$. Promotion of the antecedent requires a uniform check of the full-prefix analytic estimate. The greedy and exchange supports need a separate comparison before identification with the existential support.
* **R08, R09 and R24 native artifacts.** Only the reconstructed mathematics in §1 is admitted. For original-file equivalence obtain the missing ZIP, verify the complete 772-member inventory and 771 manifest digests and rerun both unmodified modes in separate extractions. Resolve every input and digest delta. The absent final audit, detached build receipt and finalizer need their own custody checks. A matching console summary cannot do this.
* **Finite heights.** At 330 target 2 the exact missing step is a cap-seven integral lift or a checkable infeasibility certificate for its 144-column Sturm fiber. The one-wide caps at 690 and 714 need a cap-one witness or exclusion. Failed searches, including time-limited integer searches, provide neither. The height-two relations at 330 only control homogeneous directions.
* **R21.** For $R=6$ first compute the restricted integer response ideal of the 199,353-variable filter, with independent image containment and primitive-lift certificates. A proper multiple of $m$ excludes cap two there. Equality still leaves the bounded affine problem. The unrestricted all-wide problem needs its own equations. No 53,130 distance, covering radius or surviving selector was computed.
* **R22.** A polynomial uniform result would need independent quantitative deleted-polar or bounded nonzero affine control. The packet degree is exponential. No ABC, Axiom D, ERH, Artin, Dedekind or GEOM closure follows. Gate C stays **0/6**.
* **R25.** The prime-nongap theorem gives no contradiction if every small prime is a gap. A general exclusion would need to force another sufficiently small coprime pole order or bound the actual integral affine class without it. A putative counterexample needs a full compatible Laurent lift and certified high height in its stated support. The numerical padding and the rank-one trace-only nodal example do not supply one.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Proposed `ACTIVE_ERRATA.md` rows for the lead. The tracked register remains unchanged.

| Source | Claim or mechanism | Verdict | Decisive obstruction and scope | Evidence |
|---|---|---|---|---|
| BIG4-T2 R11 | Fixed-width spanning by individually eligible eta quotients | REFUTED | At 3606 at most 1287 nonconstant lines for dimension 1807. Saturated combinations remain possible | §1E |
| BIG4-T2 R12,R15 | Uniformly short individual eta frame or automatic ring equality from the chosen field generators | REFUTED | Window 1 at three primes needs height at least $N^{4/21-o(1)}$. The specified pair has defect 2581228386239648 at 53130 | §1E |
| BIG4-T2 R17,R23 | Integral Euler data, norm-one inverse and additive gaps suffice for a Laurent lift | REFUTED | $T_2=0$, $T_4=-2I$ force the regular coefficient one, then scalar $T_3$ contradicts the array. Finite model only | §§1G–H |
| BIG4-T2 R24 | Old upper endpoint interpreted as optimal | REFUTED | New exact height 89478486 by the first dummy facet and 282-row witness. Original bracket valid | §1G |
| BIG4-T2 R03,R09 | Replace the deleted minimum by the full one or infer primitive height from a short frame | REFUTED | At 330 the full minimum is half, target 2 deleted is strictly smaller. Even 79 cap-two relations coexist with primitive lower seven | §1C |
| BIG4-T2 R07 | Mass or zero count determines the optimum or the exchanged support | REFUTED | At 714 two optimal residual choices exchange one index and change the distance at fixed mass and zeros. At 30 there are exact capacity holes | §§1C, 1J |
| BIG4-T2 R10 | Equality of response ideals suffices to compare primitive and nonzero heights on arbitrary sparse supports | REFUTED | Level 37 has fixed ideal 2 and $t=1$ with divergent primitive height. Sturm omitted | §1D |
| BIG4-T2 R19 | Complete nontrivial same-index averaging at all-wide cap two | REFUTED | Twice 632815136 falls short of the supplied degree. Partial and unrestricted choices are separate | §1I |
| BIG4-T2 R20 | Sparse Hecke row filter is a global projector or inherits the ambient ideal | GUARD | Old trace-zero block has determinant three after adding identity. Filter ideal still needs proof | §1I |
| BIG4-T2 benchmark | Transfer cap 118 to the two stipulated small windows | REFUTED | One-cusp 55296 has mass 2991530 and fixed all-cusps 55280 mass 1064133. With supplied $m$, necessary caps are 528 and 1485 | V `mass_inputs` |
| BIG4-T2 verifier | Treat a partial log or sourcebook replay as archive certification | GUARD | `verify_turn2.py` reports constant LP totals even on `--only`, zips quote/range lists without checking equal counts, and checks listed files without proving exhaustiveness. No assertion that the missing archive itself is corrupt | §1J |

## 5. DO-NOT-REDO & KILL CRITERIA

* IF a cap for the 4096 model falls below 89,478,486 at response one THEN check the dummy facet and congruence before any solver search. Retire the old width-75 optimization problem.
* IF a proposed high-genus lift has a prime nongap $p$ with $g>(p-1)^2$ THEN reject it by §1H. IF a prime operator is scalar THEN use the stronger $p(p-1)/2$ ceiling.
* IF the 330 cap-seven search ends without an exact witness or an independently checkable exclusion THEN keep $[7,8]$. Do not rerun the 77-direction search for a homogeneous lower bound.
* IF a proof needs short affine lifts THEN require both nonzero response and the full oldspace equations. A short homogeneous frame or real LP endpoint alone fails the test.
* IF the $R=6$ image is zero or a proper multiple of the supplied degree THEN abandon its cap-two search. IF it equals the degree THEN test the bounded primitive fiber directly.
* IF a claim depends on original ZIP bytes THEN keep it qualified until direct hash and manifest replay. The original upper witness and the new optimum have separate identities.

The two Markdown digests below are computed from LF UTF-8 after zeroing only the report and inbox digest slots in each record to 64 zeros. The verifier digest is literal. The handback supplies all three literal hashes.

```yaml
completion_record:
  proved: "[theorem | independent_audit | instance] The 4096 model has primitive height 89478486. At 53130 the sign packet gives m_f below 10^188. The 126 full-space LPs certify 77 primitive minima with integral lifts. [implication | independent_audit | class] Full Laurent weight-two squarefree systems with a prime nongap p have genus at most (p-1)^2."
  open_assumptions: "Missing Turn-2 archive and detached originals, supplied analytic prefix law, 330 Sturm cap seven, 53130 unrestricted affine existence and the R=6 ideal, general ring-lift obstruction and universal anchors."
  hunches: "none"
  refuted: "Universal fixed-width individual eta spanning, full Laurent realizability of the split obstruction, full-polar substitution, and nontrivial complete same-index cap-two averaging at the benchmark."
  do_not_redo: "IF the 4096 interval is reopened THEN use the sharp witness. IF the restricted ideal is zero or a proper multiple of the benchmark degree THEN stop the R=6 cap-two route."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — The prime-nongap obstruction reaches nonscalar T2 and the affine benchmark separates exact primitive height from homogeneous control."
  audit_needed: "Independent proof review of the new prime-nongap induction. Original-file verification requires the missing Turn-2 archive."
  next_attack: "Compute the R=6 filtered integral response ideal at 53130 with both image inclusions and a primitive generator."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_hostile_audit_w20_big4_turn2.md 85930010f2ee71e2bdb45e2201d2e9ad5d961c1ff03e366216cdd9da0874c414"
    verifier: "attacks/checks/astra63_w20_big4_turn2_audit_check.py 3db51ee9306b3dce1891263f8ad5354a1785c375714c126948481f5b1f38ac52"
    inbox: "wiki/inbox/20261212-233242_astra63-w20_big4-turn2-audit_fab6.md 17859ba638f44c0bbdaee00640379b4cdb8a940997074b1ed94c45af18e6049e"
```
