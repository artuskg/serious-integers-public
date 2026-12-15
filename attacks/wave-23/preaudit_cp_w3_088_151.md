# Wall 3 · CP-W3-088–151 · 1-LINEAGE [unchecked] PRE-AUDIT DOSSIER
**Astra + Astra = 1 lineage, ZERO 2-family credit** · **BUGS-FOUND-NEEDS-LAB-PATCH**

Rule 11 / §5.1 guardrails 4–5. No promotion, formal certification or gate change.
For blind Carbon/Fable review send only the marked neutral interval plus the raw inputs. Withhold this header, findings and record until the independent first pass is frozen.

<!-- BEGIN NEUTRAL -->
## Neutral statement and evidence

Initial `git rev-parse HEAD` and audit baseline `d9af9895869de2c51bef20b55886f6df2da89a87`. During review HEAD advanced to `44d41a79ed94723fb0d1986cdb1b405bdc009147`. The 128 inputs and index match both commits and the rehashed working copies. The nine earlier imports in 151:67 match their cited `c086af6749608e5e89c0bad258512b336836a474`.
All raw inputs remain under `attacks/persistent/astra63_programm_a_wall3/`. Here `NNN:L` means `CP-W3-NNN.md:L` and `vNNN:L` means `scripts/verify_cp_w3_NNN.py:L`. `INDEX.md` gives the entry points.
Read formulas as submitted claims. Logarithms are natural unless a base is shown. Heights of points use the canonical squared norm and regulators the half-pairing determinant. Unramified includes every finite and real place.

### Pruning Map

Only the ten exact 078–087 rows in `attacks/wave-20/claims.jsonl` are used as `verified_2fam` boundaries for this map. No earlier result outside that interval is assumed.

- **Boundary.** 078 boxes, 079 lifted arcs, 082 elliptic supply, 083–084 field and isogeny recognition, 085–086 elliptic contact, 087 signed torsion orbits. No separate 080–081 input to the endpoints below.
- **Elliptic endpoint 100.** 078,082,084 → 088 → 089 (explicit option, 084/087 for its target degrees). 090 and 094 give evaluation and cardinality. 090 → 096 and independently 097 feed 098 with 094, then 099. Combine with 083–086 for 100. Retain 091 → 092 for general tensors/CM, 093 for exponent and 094 → 095 for distinct-type gluing only. 096 handles repeated types.
- **Symplectic endpoint 124.** 101 → 102 → 103 (099 box method), 104 → 105, then 103–105 → 106 → 107 → 108. Combine 103,117,120,121 and 105–108 → 123 for 124. The 122 twist examples supply sharpness. 121 refines the rank charge in 103.
- **125–129 only.** 107,110 → 125, then 123,125 → 126. 105–107 → 127 independently. 104–105,107,110,125 → 128. 127–128 and the spread bound of 104–105 → 129. These optimize torsion degrees, outside 151.
- **Linear inputs for 151.** Keep 109 → 110, 111 (only scalar centralization from 103), 079 → 112:25–27 and 111–112 → 118:25–34, 109–110 → 115:8–57, and 119. 112's density theorem and 113 → 114 → 115:59 are alternative realizations. 120 is superseded here by 135,147, with a different scale constant.
- **Core genus part of 151.** 131 cover + 133 basis → 146. Use 135:23–52 for interpolation, simultaneous avoidance and height, 144 for local indices and 145:25 only for prime classes. 147:29–68 replaces the local choices of 135. The standalone classification in 145 and the division image are unnecessary to compute the genus quotient.
- **Marked part.** 115 and independent symmetric permutations → 130. 110,112 → 131 → 132 with 111,118. 131,133 → 134 (130 for torsion disjointness). 115,118–119,130–134 → 135. The submitted chain uses 116 → 117, 122:45 and 130,132,135 → 136 → 143:22–38, applied with 147. Distinguish the specialization inputs to 136 from the conclusions of 147.
- **Refinements.** 147 → 148 (mixed or empty) → 149 (nonempty only). 115,130,134,136,149 and the inertia method of 143 → 150. 151 assembles these alternatives. Its finite octic uses 134 local parity, 144, 147:72–76 and v151, with 149 for the alternating lift.
- **Other marked endpoints.** 136 → 137. 138 and the evaluation argument of 137 → 139. 102,109–110 → 140 gives an alternative input to 139. 121's congruence method → 141, then 138–139,141 → 142. Neither 137–142 nor the full 124 synthesis is a premise of 151.

### Theorem DAG · marked family and endpoint 151

**Data (131,135,151).** Fix finitely many disjoint $A_i\subset\mathbb Q^\times$, $n_i=|A_i|=2b_i\ge4$, a fixed integer $r_i\ge0$ counting marks on type $i$, $r=\sum r_i>0$, $s=\sum n_ir_i$, $h=\#\{i\}$, $b_*=\max b_i$.
Put $c=\min_i(4b_i+(16b_i^3)^{2b_i}+1)^{-1}$, $\kappa=c/(10^6 b_*^3)$, $u=mW$, $k=\lceil u/\log u\rceil$, $C_a=\mathbb Z/a$.
For every sufficiently large $m$ and every integer $1\le W\le2^{\kappa m}$ the claim is one collection with $2^u$ degree-$m$ fields $K=\mathbb Q(z)$ per pair. Every finite subcollection has joint splitting group $\prod S_m$. Write $Z,F$ for one root set and its splitting field.

$J_i=\mathrm{Jac}(y^2=(x-z)\prod_{a\in A_i}(x-a))$. For label $j$ on $i$ choose $a_j\in A_i$, distinct rational $\xi_j$ away from zero and all branches, $t_j=a_j\prod_{a\ne a_j}(a_j-a)\,s_j^2$ within $A_i$, for suitably large integers $s_j$.
$x_j=a_j+t_jz^2(1-z/\xi_j)$, $G_j=(x_j-z)\prod_{a\in A_i}(x_j-a)/z^2$, $C$ the smooth proper normalization of $w_j^2=G_j$, $P_j=[(x_j,zw_j)-\infty]$.
Choose the $G_j$ squarefree with disjoint zero sets missing zero and the marks. Their degrees are $3n_i+1$. At infinity one common quadratic inertia gives $d=\deg z=2^r$, $g_C=1+d(\sum_j(3n_{i(j)}+1)-3)/4$. Zero splits rationally. Fix $O$ above zero.
For disjoint discs about $\xi_j$ and $R$ enclosing discs and marks, require $|x_j-a_j|>R+|a_j|$ on its boundary and on other discs. Inverting on $|x|\le R$ and deforming to $\xi_j$ identifies the lifted surface with a once-punctured fibre on integral homology. Other sections extend. These loops give all geometric Tate translations over torsion. Odd frame connectedness survives the abelian base change by perfectness.

**Linear tests (109–112,115,118–119,132).** Assume $b_i\ge2$, one isolated odd prime per branch label, distinct within each type. A depth-one isolated collision has thickness two. At odd Tate prime $p$ use two collision primes distinct from $p$. A unit shear normally generates the special group if every extension of degree $\le b_i$ acts irreducibly modulo $p$ (connected transvection graph, then integral lifting). Commutators cancel the two residual-characteristic components.
At three this gives geometric endomorphism ring $\mathbb Z$. For $D=[K:\mathbb Q]$, $H\ge\max(1,h_{\rm st},\log(bD))$ the effective isogeny cutoff is $((14b)^{64b^2}bDH^2)^{1024b^3}$. A proper stable subspace gives a primitive quotient of degree at least $p$ over an extension of degree $\le b$.
For this application one uses $D=m$, $H=u$ eventually, by 119 and the norm bound below. The cutoff uses the effective isogeny theorem over degree $\le bD$ and primitivity in a rank-one Hom group (111:31–33).

The balanced Thomae products of within-half branch determinants over half-partitions have projective height $R_0=b\,h(z)+O(1)$ with one moving branch. With $C_b=6\cdot2^{2b}\log(2^{2b})$,
$|h_{\rm st}-R_0/2|\le2C_b\log(3+R_0/4+b\log2)+2b\log2+(b/2)\log\pi$.

Set $P=\max_i((14b_i)^{64b_i^2}b_i u^3)^{1024b_i^3}$, $E_0=\max_i(b_i(2b_i+1)+n_i r_i)$, $B=\lfloor m/(16r)\rfloor$. Use $\ell\in[Y,2Y]$, $Y=LP^{2E_0}$ outside prior private primes, for sufficiently large fixed $L=L(C,\text{marks})$.
On the punctured cover a single affine frame torsor has degree $\le P^{E_0}$. Tame specialization and the twisted Weil bound give $\ge\ell/2$ solutions per permitted Frobenius. By 112:25–27 the frame covers extend tamely over good $\ell$ above their degree. A fraction $\ge c$ in each odd multiplier slice passes irreducibility of powers $1,\ldots,b_i$ by the norm torus in degree $2b_i$.
Greedy cover through $P$, the sign tests below, and odd point tests through $B$ require at most $3+s+r\pi(B)+(4/c)\log(hP)\le m/8$ distinct $z$ eventually. The latter use $\mathrm{diag}(I,\ell I)$ and column $e_1$ on one mark, zero on the rest. $e_1$ survives modulo the image of Frobenius minus identity.

With isolated branch places unramified in $F$ and $K\cap\mathbb Q^{\rm cyc}=\mathbb Q$, 115 allows all permutations and common multipliers $\lambda$ compatible on $F\cap\mathbb Q^{\rm cyc}$. Odd special groups are independent. At two $g\equiv I\bmod2$, $M=(g-I)/2\bmod2$ in transported frames.
For $T_a=[(a,0)-\infty]$, $\langle MT_a,T_b\rangle=\chi_{a-b}(\lambda)$ for $a\ne b$. The diagonal sum over $Z$ is $\chi_{\prod_{z\in Z}(a-z)\cdot(\prod_{b\ne a}(a-b))^m}(\lambda)$, additive quadratic characters. At one root the diagonal is free. The special index there is $\prod_i\big(2^{n_i^2}\prod_{j=1}^{b_i}(1-2^{-2j})\big)$.
Over $F^{\rm cyc}$ the first layers are even pairs of $N_a=v_a\otimes v_a^\flat$, $v_a=T_z+T_a$ dual to $T_a$. Label commutators supply off-diagonals at level four. A stabilizer of multiplier $-1\bmod4$ contributes $[X,N_a]=N_a+Xv_a\otimes v_a^\flat+v_a\otimes(Xv_a)^\flat$ for $X=M(g)$. Squaring lifts the full level-four kernel.

**Sections and sieve (133,135,146–147).** In $L(mO)$ use one normalized monomial $f_n$ of pole $n$ per nongap (powers of a function of pole $>2g_C$ times minimal representatives in each residue class), $f_0=1$. For coefficient vector $a$ the cleared norm satisfies $\log\|a_C^{m+1}z^m\mathrm{Norm}(f)\|_1\le d\log\|a\|_\infty+O_C(m+1)$ with fixed denominator $a_C$. Reducedness and avoidance of a fixed divisor cost $O_C(1/q)$ at good $q$.
Take $m\ge4g_C+6$ sufficiently large, modulus $M_0$, centre $v$, $\log(M_0+2+\|v\|_\infty)\le Au$, box $a=v+M_0 B_m t$ with independent uniform integers $0\le t_i<X=2^{6u}$. The shear $B_m$ is unimodular with entries $O_C(m)$.

For each $Q\ge2$ the probability that some $p>Q$ outside the fixed exclusions with $p\nmid M_0$ loses $\ge2$ geometric support points is $\le c_C/Q+O_{C,A}((m+u)^5/\sqrt X)$. Through $\sqrt X$, count a triple, two doubles or a doubled degree-$j$ point ($j\ge2$), cost $O_C(p^{-2})$ by Riemann–Roch.
Above $\sqrt X$ the binary norm partials have Sylvester determinant $D_0$ of degree $D_1=(2m-2)d$. Two losses force the determinant and all cofactors to vanish. Projected triple and two-double incidences have codimension at least two by length-three/four evaluation with one/two free fibres.
Choose a coprime cofactor combination and last direction $b_l=1$ with $D_0(b)\ne0$ using the grid $0,\ldots,D_1$. The eliminant has degree $O_C(m^2)$ and log coefficient sum $O_{C,A}(m^3+m^2u)$. Discard zero evaluations at cost $O_C(m^2/X)$. For remaining prime divisors use $D_1(1/p+1/X)$ conditional cost. Primes dividing $D_0(b)$ use the full grid before conditioning.

Choose $Q$ first so $c_C/Q<1/4$. Take odd $q_0$ unramified in the fixed marking splitting field, $a_0=2mq_0$, $2^b$ the first power above $u^2+k$. For $1\le j\le k$ take least primes $q_j\equiv1+a_0(u^2+j)\pmod{a_0 2^b}$. Linnik gives $u^2<q_j\le u^{O(1)}$ and $2u\le\sum\log q_j\ll u$.
At these shared primes $f\equiv1+q_j f_m\bmod q_j^2$ gives tame total ramification at $O$, $v_{q_j}(z)=1/m$ and good reduction. At fixed exclusions including $2,q_0$ and $p\le Q$ use $n=m$ for $p\nmid m$, else $m-1$, and $f\equiv1-p^{\nu n}f_n\bmod p^{\nu m+1}$.
Choose fixed $\nu=\nu_p$ making $z^nf_n$ a unit congruent to one on $z=p^\nu t$ for all $n$, and $v_p(d_{ja}-1)>2v_p(2)$ for the signs below. The scaled forms $t^m-1$ or $t^m-t$ are separable. All completions there are unramified. At $\ell$ impose a reduced divisor through the residue list.

At stage $u$ choose private primes in $[2^{3u},2^{3u+1}]$ split over the marks by fixed-field Chebotarev and Brun–Titchmarsh, outside $1\bmod q_0$ as is $\ell$. Use pole orders $m-2,m-l$ with simple residual zeros and leading digit of valuation one, $2m/3<l<3m/4$ prime and $q_L\not\equiv1\bmod l$. Each branch prime has one simple depth-one collision, all other slots good.
Avoid prior reservations and earlier norms' discriminants, leading coefficients and marked values at new private primes ($O(u^3 2^u)$ exclusions). Require later divisors reduced and avoiding marks and infinity at previous private primes, losing $O(\sum_{v\ge m_0} v2^{-2v})$. $\log M_0=O(u)$. Shift the constant to localize all real zeros near zero before sieving.
Total ramification, the long prime cycle and a transposition give $S_m$. Private transpositions isolate each factor. The norm and contacts give $2u\le m h(z)\ll u$, $1+h_{\rm st}(J_i)^+\asymp W$. Persistent nodal inertia separates geometric isogeny classes and identifies their field as $K$, giving $u\le\Delta_{\rm good}\le\delta_K=\log|\mathrm{disc}K|/m\ll u$.

**Signs (130,134).** Put $d_{ja}=1-z/\xi_j$ for $a=a_j$ and $(x_j-a)/(a_j-a)$ otherwise. $U=K(\sqrt{d_{ja}})$, $M$ its normal closure. Use $\Omega_{\rm all}=F(\text{torsion of all conjugate slots})$. Off 2, bad coefficients and within-label resultants, at most one factor of $G_j$ vanishes at an integral parameter. Its valuation is even. For nonintegral $z$, odd degree forces even $v(z)$. Local squares at exclusions and positivity give ordinary unramifiedness and rational square norms.
For each bit require a triple of distinct embeddings into one odd rational completion with good split-branch reduction, integral nonbranch points, equal moving signs and point-sign words $w,w+e_{ja},w$. For 134 alone, spanning first-two differences with any third word suffice. Commuting Frobenius with a swap, then swapping with the third fixed root, isolates a pair in $V=\ker((\mathbb F_2^s)^Z\to\mathbb F_2^s,\sum)$.
Thus $\mathrm{Gal}(M/\mathbb Q)=V\rtimes S_m$. Under 115 and independent symmetric permutations, one more swap gives even level-four diagonals, cancellable using squares, off-diagonal commutators and the level-eight kernel. Over all conjugate torsion this gives every even half-point pattern. Acting on a pair at $x,y$ with a paired layer at $x,w$ isolates $2v_a$ at $x$ modulo four. Doubling lifts. This gives 2-saturation, $M\cap\Omega_{\rm all}=F$, $U\cap\Omega_{\rm all}=K$.

**Height and full translations (116–117,122,136).** For geometrically simple nonisogenous principally polarized dimension-$g$ varieties let $l=2g$, $H=1+\max(0,h_{\rm st}(A),h_{\rm st}(A'))$. Use pairs with each projection injective. Match under polarized good-model isomorphisms modulo $\pi_v^{a_v}$ with total available weight $G=\sum a_v\log Nv/[L:\mathbb Q]$, positive and at least a fraction $f\in(0,1]$ matched per pair.
For $0<T\le f^{l+2}\min(G,H)$ put $H_1=H+\log^+(1/T)$, $n=4\lceil2^{30}(l+1)^9H_1/T\rceil$, $t=T/(2^{13}l^2)$. At both heights $\le t$, 116 gives $\le l!(4ln/f)^l$ pairs. It uses $n^l$ evaluation rows of $l$-fold sums, $q=\lfloor nf^2/32\rfloor$ and
$nT/256\le3qGf^l/8\le J_{\rm ev}\le2l^2nt+2^{20}(l+1)^4H_1$.

For a single geometrically simple principally polarized $A/K$ take $H=1+h_{\rm st}(A)^+$, $G_0=\max(\Delta_{\rm good},\Delta_{\rm pot}/(3^{4g^2}+4^{4g^2}))/[K:\mathbb Q]>0$. The $\Delta$ are local-degree weighted averages of the isogeny-field different valuations ($v_p(p)=1$) times $\log p$ on the indicated places.
117 uses one conjugate moving that field. For relative degrees $\le d'$ take $T=\min(H,G_0)/(2d'^{l+3})$, count $\le(l+2)^2 l!(8lnd')^l$. In a single degree-$e$ extension take $T=\min(H,G_0/e)$, count $\le l!(4ln)^l$, positive minimum $>t/(l!(4ln)^l)^2$.

For 136 this gives $c_1W$ below, and the fixed-section quartic duplication estimate of 122:45 gives $c_2W$ above on marks. Packing an open cube bounds the saturation index for $r_i>0$ by $(r_i c_2/c_1)^{r_i/2}$, eventually $\le B$. This and the prime tests give saturation and Gram eigenvalues $\asymp W$.
At each odd $p$ a missing row would give a $p$-division over $\Omega_{\rm all}$. A central supported $-I$ in the root stabilizer gives $-2a_\sigma=(\sigma-1)a_g$ for its cocycle, descending the division to $K$. The asserted joint image is the full product of Tate columns with only the even-sum condition modulo two per orbit and label.

**Genus and one-root tower (143–145,147,151).** In any degree-$m$ field put $K^{\rm cyc}=K\mathbb Q^{\rm cyc}$, $H=\mathrm{Gal}(K^{\rm cyc}/K)$, $U_p$ generated by cyclotomic inertia at all $v\mid p$, $c_p=[\mathbb Z_p^\times:U_p]$. Kill the simultaneous $-1$ by $R$ if $K$ has any real place, else $R=1$.
$A_K=H/(R\prod U_p)$ has order $\prod c_p/([K\cap\mathbb Q^{\rm cyc}:\mathbb Q][R\prod U_p:\prod U_p])$, exponent dividing $m$. $c_p\mid\gcd_{v\mid p}e_v$, with $c_p=\gcd(p-1,(e_v)_{v\mid p})$ in the tame case. Each active prime costs $\ge(\log p)/2$ in $\delta_K$.
For $t=\#\{p:c_p>1\}$, $\log((t+1)!)\le2\delta_K$, generator rank $\le t+1$, $|A_K|\le m^t$ and $|A_K|\le\exp(8h'e^{h'})|\mathrm{disc}K|^{1/h'}$ for integers $h'\ge1$. For $\mathcal B=\ker(\mathrm{Cl}(K)\to A_K)$ one only gets $|\mathrm{Cl}(K)[a]|\le|\mathcal B[a]|\,|A_K[a]|$.

145 realizes every $\prod C_{e_j}$, $1<e_j\mid m$, $m\ge3$, even empty, in $\lfloor e^Y\rfloor$ independent symmetric closures with $\delta_K\ll Y$, $Y\ge(1+\sum m/e_j)\log(m(k+1))$. Its trinomial $LX^m+PaX+P$, $P=\prod q_j^{m/e_j}$ for distinct primes $q_j>4m$ congruent to one modulo $2m$, uses an $(m-1)$-cycle, a swap and a no-root test.
For 147 one unramified completion kills an entire local factor. Only the shared $q_j$ remain, with $2m\mid q_j-1$, so $A_K=C_m^k$. The degree-$m$ subfields of $\mathbb Q(\mu_{q_j})$ are shared across the pair's fields. Independence is for symmetric closures.

Write $\Omega=K(J_i[\infty]:i)$, $\mathscr L=\Omega([a]^{-1}P_j:a\ge1,j)$. Branch inertia normally generates the special linear image by two odd sources and a second good place cancelling each dyadic detector's multiplier. Commuting with translations gives every odd column and every doubled dyadic column under 136.
Matching first on torsion, then on translations, leaves $UK(\mu_N:\gcd(N,\prod_{a}q(a))=1)$ unramified over the branch primes. Killing all inertia gives $\Omega^{\rm ur}=(K^{\rm cyc})^{\rm ur}$, $\mathscr L^{\rm ur}=U(K^{\rm cyc})^{\rm ur}$ with group $C_2^s\times C_m^k$. Normal closure preserves unramifiedness. Ordinary reciprocity gives $|\mathrm{Cl}(K)[a]|\ge\gcd(a,2)^s\gcd(a,m)^k$ by reduction modulo $a$.
143 also restricts surviving rational denominators to two. A half of $\sum e_jP_j$ on one type survives everywhere iff for each $a$ the rational class of $\prod c_{ja}^{e_j}$ gives an unramified quadratic over $K$, where $c_{j,a_j}=t_j$, $c_{ja}=a_j-a$ otherwise. In odd degree only the trivial class qualifies.

**Mixed groups and all conjugates (148–151).** For fixed $B_0>0$ prescribe $0\le k'\le B_0 u/\log u$ factors $1<e_j\mid m$, with $2^u$ fields per group. For $n=m/e_j\ge4g_C+4$ impose $a^{e_j}+q_j\bmod q_j^2$ for a simple degree-$n$ section avoiding $O$. Otherwise impose $1+q_j^n f_m\bmod q_j^{n+1}$, giving $t^m+1$ after scaling by $q_j^{1/e_j}$.
A fixed good prime excludes closed points of degree $\le T_0=4g_C+7$ (avoidance probability $\ge e^{-4dT_0}$ before reducedness). Impose a cycle of odd length $m-t$, $4g_C+4\le t\le T_0$, $q_0\nmid m-t$, at a new prime $v_A>u^2$ congruent to $-1$ modulo $m-t$ and to one modulo $q_0$. The residual $t$ letters cannot contain a separate orbit. Retain the prime long cycle and swap. $(l-1)\log q_L/m>u$ eventually, even for the empty group. At most $(\lfloor B_0u/\log u\rfloor+1)^{\log_2m}=e^{o(u)}$ groups preserve summability.

For $k'>0$ replace both ramified long cycles by fixed good Frobenius types $(m),(m-1,1)$ via connected pullback of $\mathrm{Frob}-1$ on the Jacobian and the Weil bound. Avoid marks and infinity at powered contacts. If needed enlarge one prime using residue $1+2mq_0\,2^{4u}\bmod 2mq_0\,2^{4u+1}$ to ensure $\sum(1-1/e_j)\log q_j\ge u$.
Add $\lceil u/\log u\rceil$ shared transpositions besides the private swap. In $y=z(z^a f_*)^{-1/a}$ for a basis generator of pole $a$, shift coordinates $m,m-1,0$ near $B_1,-AB_1/\epsilon,B_1\epsilon^{-m}$ by multiples of the modulus, $H/\epsilon^2\le B_1\le2H/\epsilon^2$ for box bound $H\ge M_0$. At $y=\epsilon t$ the normalized section is $c_m t^m+1-A t+O_{C^2}(\epsilon)$, $|c_m-1|\le2\epsilon^{m+2}$, $A=4$ for $m\equiv1\bmod4$, else zero. Real counts are three for $m\equiv1\bmod4$, one for $m\equiv3\bmod4$, zero for even $m$.

Thus $E=K(\sqrt{\mathrm{disc}K})$ is totally imaginary, $F/E$ everywhere unramified of group $A_{m-1}$. For the $t$ transposition primes $S$, $|\mathrm{disc}K|=\prod q_j^{m-m/e_j}\prod_{p\in S}p$, $\delta_E=\delta_F=\sum(1-1/e_j)\log q_j+\frac12\sum_{p\in S}\log p$.

For $m\ge7$ use the full conjugate tower $\mathcal T$ generated by $F$, all conjugate torsion and all marked divisions. Branch inertia reduces the problem to $MF^{\rm cyc}$ with the single compatibility $\mathrm{sgn}\sigma=\chi_{\mathrm{disc}K}(\lambda)$ in multiplicative notation.
For an ordered partition of sizes $m_i>0$, $b$ blocks, some $m_i>1$, over $F^{\prod S_{m_i}}$ the unramified group is $C_2^{(b-1)s}\times\prod_j C_{e_j/\gcd(e_j,m_1,\ldots,m_b)}$. Inertia bits sum to zero on each cycle. Ratios of swaps over all places kill relative block signs. Orbit-length gcd gives the local factors.
For $H\le A_m$ with every element fixing some letter, over $F^H$ the group is $(V\rtimes H)\times A_F$, $A_F\simeq\prod_j C_{e_j}\times C_2^{t-1}$. Uniform inertia powers move every letter unless trivial. The discriminant removes one swap bit. For $H=A_{m-1}$ the derived group is perfect and the maximal solvable quotient is $C_2^s\times A_F$.

### Theorem DAG · independent endpoints and branches

**Elliptic chain 088–100.** For elliptic curves over $K$ with all residual modules irreducible, use a distinct $q_i>3$ per type and two degree-one completions there. Require $v(j_i)=-1$ at the first and $j,j-1728$ units for the others there and for all at the second. Cancelling determinants and lifting shears gives the full common-determinant group with multiplier in the cyclotomic image, for every quadratic twist.
For fixed $r\ge1$, $t=A/b$ reduced in $|A|\le B$, $1\le b\le B$ or $A=1$ (dimensions $h=2,1$), take $z^2+z^{m-4r}\prod_{i=1}^r(z^2-4i^2)^2=t$, $j_i=1+1/(z-2i)$.
088 claims exceptions $O_r(B^{h-1/4})$ simultaneously for $4r\le m\le B^{1/200000}$. 100 takes $O_r(B^{h-1/8})$ after requiring simple primes $q>3$ in $b$ of total log $\ge3\log B/4$. The separate pair is $r=2,m=9,t=1/17,B=17$ without the upper restriction.
089 uses $u=1/z$, $T=-X^9(17\Phi_9(1/X)-1)$ for the displayed left side $\Phi_m$. The norms of $u,u+2$ are $17,15179761$ in absolute value. For each curve, a stable line forces a common subset size $0\le k\le4$ in the two twelfth-power Frobenius congruences away from the excluded primes. The gcds compare the characteristic polynomials of $k$-subset products of conjugate twelfth powers against the two Frobenius twelfth powers. Four nonsplit rows cover their prime support and the primes of 089:29–34.
For the traces in curve order the rows $(q,z,a_1,a_2)$ are $(89,61,5,10),(89,73,-10,6),(103,37,4,19),(233,167,11,-14)$. Require $q\ne p$ and nonsquare $a_i^2-4q\bmod p$ for odd $p$, odd trace for $p=2$.

For geometric targets of $\prod E_i^{d_i}$ over $L$, $d_i\ge0$, $g=\sum d_i>0$, $K=\mathbb Q(z)\subseteq L$, take the common Hom field $L'$ with $e=[L':K]\le3^{\sum d_i^2}[L:K]$. 090 gives $N=\exp\ker\eta\le b(N)\le e$ for integral Hom evaluation, multiplicative $b(2)=2$ and $b(p^a)=(p+1)p^{a-1}$ otherwise.
For $F$-simple distinct types in 091 the positive tensor bound per active block is $\sqrt{\mu_i\mu_i^\vee/a_i}/(N_i b_{R_i})$, with projected exponent $N_i$, polarization exponent $a_i$, dual polarization $a_i\lambda_i^{-1}$ and regular trace-dual exponent $b_R=\exp(R^\#/R)$. 092 replaces this last denominator by $[R^\#:R]^{1/\dim_{\mathbb Q}D}$ for locally right-principal adjoint dual, $D=R\otimes\mathbb Q$. On a saturated maximal imaginary quadratic line $I$ the exact loss is the least integral norm in $[I]^{-1}$, $\le\sqrt{|\Delta|/3}$.

Put $J_2(v)=v^2\prod_{p\mid v}(1-p^{-2})$, $\delta=[K\cap\mathbb Q^{\rm cyc}:\mathbb Q]$. 093 bounds torsion exponent $n$ by $J_2(n)\le\delta e$ and $\prod_{p^a\parallel n}(1-p^{-2})p^{\lceil3a/2\rceil}\le e$. 094 maximizes $\prod(u_iv_i)^{d_i}$ over $u_i\mid v_i$ with $[K(\mu_{\mathrm{lcm}\,u_i}):K]\prod u_iJ_2(v_i)\mid e$, giving $M(e)$.
For gluing exponent $n$ the cost in 095 is $nJ_2(n)\le e$ for multiplicities one. With repeats 096 gives $nJ_2(n)\prod_{p^2\mid n}(1-p^{-1})\le e\min(\delta,2^{\omega(n)+[2\mid n]})$.
097 uses a minimizing Tate lattice or a stable index-$p$ neighbor. At full matrix depth $s>\ell+v_p(2)$ for scalar depth $\ell$, the rank-$k$ support determinant valuation is $\ge-kb/2$, $b\in\{2s,2s-1\}$, $p^b\le C_p[\mathrm{SL}_2:K_{\rm stab}]$, $C_2=256$, $C_{p>2}=4$. At smaller depth use $2s$ and 096.

098–100 put $V=16\sqrt{e\min(\zeta(2)2^{\max_{a\le e}\omega(a)},\delta\max_{a\le e}a/\varphi(a))}$, $H=\max(1,\log B/m)$, $E=e\max(1,m/\log B)$, $F=1+\log(E)/H$.
$T=H/(2^{27}E)$, $C=2^{98}(r+1)^2 E^2 F^2$, $U=VC^2/T$. For coordinates of rank $k_i$ under a rational inverse isogeny, 100:55–61 uses $g_0=\delta_{\rm good}/(12me)\ge H/(32E)$ and at most $C/2$ abscissae through $T$ across twists to claim
$h_0(P)\ge(T/V)\sum_{k_i>0}C^{-2/k_i}$, $H_A=1+h_{\rm st}(A)^+\le2^8g(r+1)HF$, $n^n\mathrm{Reg}\ge\max(U^{-n},(T/(gV))^nC^{-2\min(g,n)})$.
For $m\le\log B$ the rank-$k$ relative loss exponent is $3/2+4/k+\epsilon$. The subgroup count at squared height $s$ in rank $\le n$ is $\le M(e)(1+2\sqrt{Us})^n$, $M(e)\le(\zeta(2)^r e)^{2\max d_i/3}$. A translated squared radius $T/(4gV)$ costs at most $M(e)C^g$.
100:75–81 exhibits simultaneous support ranks $(2,2)$ by adjoining $\sqrt3$ and the four ordinates at $\pm\sqrt3/25$, degree 32 over $K$. The simple lifts at $131,443$ and their sign changes distinguish the four square classes.

**Symplectic chain 101–124.** Now $n_i=2b_i$, $P_b(p)=\prod_{j=1}^b(1-p^{-2j})$. 101 gives index $\ge p^{bt}$ for $g-I$ in a subring missing part of $p^{t-1}M_{2b}(\mathbb Z/p^t)$, $b\ge2$. For full projection exponents $p^{t_i}$ and no pure $V_i[p]\otimes w$, 102 gives $\prod p^{b_i t_i}\prod_{t_i\ge2}(1-p^{-n_i})$, improved to $p^{n_i-1}$ per depth-one slot.
For principally polarized sources of finite joint special index $I$, 103 gives $\prod N_i^{b_i}\le\Delta=Ie\prod\zeta(n_i)$, $\deg\eta\le\Delta^{2\max d_i}$. 104 takes signed pairing divisors $a_j$ sorted on $\Lambda\subset\Gamma$, length $r$, spread $D=\sum_{j>b}a_j-\sum_{j\le b}a_j$, $S=\sum_{i<j}(a_j-a_i)$.
The displacement stabilizer has special volume $\le p^{-((2b+1)r+S)/2}$ with reference volume $P_b(p)$ and forces multiplier depth $\max(0,\lceil(r-D)/(2b)\rceil)$. Write $r=2s+\epsilon$, $\epsilon=0,1$. 105 gives exact special minimum $L_b(p,r)=p^{(2b+1)s+2b\epsilon}P_b(p)/P_{\max(0,b-s-\epsilon)}(p)$, similitudes adding $\varphi(p^{\lceil s/b\rceil})$.

106 uses $c_p=\max_i\lceil\lfloor r_{ip}/2\rfloor/b_i\rceil$, $C=\prod p^{c_p}$. Maximizing $\prod p^{d_i r_{ip}}$ at cost $[K(\mu_C):K]\prod L_{b_i}(p,r_{ip})\le E$ gives $M_*(E)\le M_X(E)\le M_*(IE)$. 107 uses actual displacement indices dividing $e$ for exact degree, bounding relative lattice spread by $p^k\le Ie$.

108 sets $D_i=n_i(n_i+1)/2$, $\alpha=\max_{J\ne\emptyset}\sum_{i\in J}n_i d_i/(1+\sum_{i\in J}D_i)$, $\mathcal A=\{i:n_i d_i\ge\alpha D_i\}$. For fixed open image, $M_X(E)\sim(e^\gamma J_{\mathcal A}Z_{\mathcal A}\mathcal W E\log\log E)^\alpha$.
$J_{\mathcal A}$ is projected index, $Z_{\mathcal A}=\prod_{i\in\mathcal A}\prod_{j\le b_i}\zeta(2j)$. $\mathcal W$ maximizes remaining $\prod p^{r_{ip}d_i/\alpha}$ divided by stabilizer index in the projection kernel. For 120, $J_{\mathcal A}=\prod_{i\in\mathcal A}2^{n_i^2}P_{b_i}(2)$ and 123 gives
$\mathcal W=\prod_{i\notin\mathcal A}\left[2^{n_i\max(\sigma_i,2\sigma_i-1)}\prod_{p>2}\max(1,p^{n_i\sigma_i-D_i}/P_{b_i}(p))\right]$, $\sigma_i=d_i/\alpha$. The special dyadic minimum is $\max(1,2^{r-n_i},L_{b_i}(2,r)/I_{b_i})$, $I_b=2^{4b^2}P_b(2)$.

112's alternative box theorem uses $\alpha_0=1/(2^{20}(b+1)^6)$, monic integral degrees and log coefficient heights $\le B^{\alpha_0}$, total degree $\le B^{1/8}$, exceptions $O(B^{h-1/4})$. 113 interpolates $\Phi_m(\pm c_j)=Nm+j$, derivative one, with pairwise disjointness to $B^{1/200}$ and product to $\log B/(8\log2)$.
114 separates labels, giving the product to $T_0=\exp(\sqrt{\log B\log\log B}/20)$ with exceptions $O(B^h/T_0^2)$, pairwise and residual tests to $B^{\min\alpha_0/2}$. 118's unmarked list uses $\ell\ge(16(s_0+2))^2 P^{2\max b_i(2b_i+1)}$, $s_0$ deleted points, length $\le1+(2/c)\log(hP)$ for $h$ types.
120 gives $2^{mW}$ independent unmarked fields with $\kappa=c/(10^5 b_*^3)$, $3W\log2\le h(z)\le(8\sum n_i+40)W$. 122 takes products of restrictions of quadratic twists with independent ordinate signs and fixed abscissa degrees, giving a dense cyclic point of height $\asymp W$.

124 uses the same Hom-field bound as 100, $g=\sum b_i d_i$, $l=2g$, $I=\prod I_{b_i}$, $W/c_0\le1+h_{\rm st}(J_i)^+\le c_0 W$, $c_0\ge1$.
$T=W/(2^{13}l^2 c_0e)$, $n_0=2^{36}(l+1)^9 c_0^3 e(1+\log(e)/W)$, $C_i=n_i!(4n_i n_0)^{n_i}$, $U=\Delta^{1/\min b_i}(\max C_i)^2/T$. Then $h(P)\ge T\sum_{k_i>0}C_i^{-2/k_i}/N_i$, loss exponent $1+1/b_i+4b_i/k_i+\epsilon$.

Generating threshold $\ge T(\Delta^{-1}\prod C_i^{-2b_i})^{1/\sum b_i}$. For ranks supported on $J$ divided by $\sum_{i\in J} b_i$ take maximum $\rho$. In increasing $N_i$ order restrict to preceding kernels and take maximum contraction ranks $t_i$ of successive images.
Here contraction rank is the maximal image rank of evaluation at one common vector on the point side. By 121, $n^n\mathrm{Reg}\ge\max(U^{-n},T^n\Delta^{-\rho}\prod C_i^{-2t_i})$. The rank count uses $M_X(e)(1+2\sqrt{Us})^n$, the translated squared radius $T/(4\max N_i)$ costs $M_X(e)\prod C_i^{t_i}$.
124 also gives $H_A\le1+g c_0W+(\max d_i)\log\Delta$ and $M_X(E)\le(IE Z_{\rm all})^{\max_i 2d_i/(n_i+1)}$.

**Further exact costs.** 125 gives first excess-bit degree $2^{\min\dim\langle\mathcal B(E,D)\rangle}$ over isogeny lattices, $\dim E+\dim D=n+1$, independent diagonal bits and ordered off-diagonals $[a-b]$. For the original source restrict to $\dim E=1$. A quadratic on some target suffices iff all positive differences across some inclusive pivot are squares. 126 gives $[L^{\rm cyc}:K^{\rm cyc}]\ge2^{2k-1}$ for $k\ge1$ excess bits if $\sqrt{-1}\notin L$, and $[L:K]\ge2^{k+1}$ always for $k\ge2$.

127 for image index $J$ containing level $N$ and $r_{ip}\ge n_i v_p(N)$ gives exact minimum $\varphi(C)\prod L_{b_i}(p,r_{ip})/J$ for individual isogenous factors. 128 for full moving image restricts $C$ and this numerator $D_o$ to odd primes. Multiply $D_o$ by the least dyadic stabilizer index in the image over multipliers $1\bmod C$. First gains use 125 jointly modulo $[(-1)^{(p-1)/2}p]$ for $p\mid C$.
129 for $r_{i2}\ge2n_i$ and $b_i\ge2$ gives $D_o\varphi(2^{c_2})\prod_i L_{b_i}(2,r_{i2})\,2^{\dim V+[c_2=2,\ v_2\notin V]}/\prod_i I_{b_i}$, $V=\langle v_p:p\nmid2C\rangle$ for parity vectors of unordered difference valuations.

137 for one root gives degree cost $\prod\delta_i^{n_i}$ for marked overlattice indices $\delta_i$. Over any finite $K\subseteq T\subseteq\Omega_{\rm all}$, rank-$k$ minimum at degree $\le E$ is $\mu_{ik}/\lfloor E^{1/n_i}\rfloor^2$ for original least rank-$k$ determinant $\mu_{ik}$.
Over all roots coherent lifts cost $\prod_{Z,i}(2^{-\dim E_{Zi}}\prod_z\delta_{iz})^{n_i}$ over torsion, times $2^R$ over $F$. Here $E_{Zi}$ intersects the half-directions $(2D_{iz}\cap\mathbb Z^{r_i})/2\mathbb Z^{r_i}$, $R$ is the rank over $F$ modulo squares of $\prod_j c_{ja}^{|Z|e_j}$ for $e\in E_{Zi}$.

138–139 for pairwise geometrically nonisogenous principally polarized geometrically simple types with integral scalar endomorphisms and points in the rational marked spans assume translations over a Galois torsion overfield $\Omega$ contain a lattice of index $I_0$ scaled blockwise by $a_i$. For isogeny field $E$, opposite symplectic flags give $\prod D_i^{b_i}\mid\Delta=I_0[\Omega E:\Omega]$. With minimum $\mu_i$ and least eigenvalue $\lambda_i$ for $G_i/a_i^2$, rank-$k_i$ contribution is $\ge\max(\mu_i,k_i\lambda_i)D_i^{-1/k_i}$.

140 for saturated rational lists over exactly the torsion field uses $I_0=1$, $a_i=CF_i$ (scalar difference and supported matrix-ideal depths), $\varphi(C)\prod F_i^{b_i}\le J\prod\zeta(2b_i)$ for open image index $J$. The moving case permits $C=F_i=4$, $a_i=16$.
For a marked generating set 139 gives descent of the presentation and threshold $\ge(\Delta^{-1}\prod_i\mu_i^{b_i})^{1/\sum b_i}$. Its regulator bound is $\lambda^n\Delta^{-\rho}$ for $\lambda=\min_i\lambda_i$, where $\rho$ maximizes the joint contraction rank on each supported subspace divided by its simple dimension sum.
141 pairs tensor sublattices spanning the same space with integral cross-pairing on multiplicities. For source counts $\le C_i$ through $T_i>0$ and $R_i=D_i C_i^2$, 142 gives $n^n\mathrm{Reg}\ge\prod T_i^{s_i}R_i^{-t_i}$, $h(Q)\ge\sum_{k_i>0}T_iR_i^{-1/k_i}$ and free count $\le\prod R_i^{t_i/2}$ at translated squared radius $\min T_i/(16n)$, $n>0$, successive ranks $s_i$ and contraction ranks $t_i$.

### Independent AWS `-B -O` Replay Receipt

The designated AWS worker, fresh `local-replay`. Local SHA-256 manifest order is `CP-W3-{088..151}.md` then `scripts/verify_cp_w3_{088..151}.py`, relative names, two spaces, LF. Worker `sha256sum -c MANIFEST.sha256` returned 0 with 128 matches in `logs/parity.txt`. The index was copied and compared separately. The ten prefixes in 151:76 match.
- `MANIFEST.sha256` — `790e44e4947e52db8c6954766182060655929db6686fffa5997c6e157ec4b684`
- `INDEX.md` — `449defc44f98eb3d39ea3bb7798c8380b2e190b6ec4e537a7b3ca5b901ddbdd3`
- `replay.py` — `6ab8eb0b4b2795f327d90cf05832d32034034a00fa4ba8f96620e9bf29d21834`
- `logs/exit.tsv` — `36f4ec70db94799388e8ddf96cf4ec9ed1846e74217a933b471d78e6c2aaa037`
- `logs/SHA256SUMS` over the supplied replay logs — `a71f512489bbf4b8edc744aed2fdd8839f9b5254ca87f6ac728bc1a6c8aaabea`

Fresh process per input, `python3 -B -O scripts/verify_cp_w3_NNN.py --self-test`. Python 3.12.3, SymPy 1.14.0, NumPy 2.5.5, SciPy 1.18.1, PARI/GP 2.15.4. Each `logs/NNN.exit` records the integer exit, `logs/NNN.log` combined output. Ranges are inclusive.

| Verifiers | Exit for each | Passed | Failed | Computation exercised |
|---|---:|---:|---:|---|
| 088–100 | 0 | 13 | 0 | Elliptic traces, orders, lattices, height examples |
| 101–108 | 0 | 8 | 0 | Symplectic indices, volumes, optimization |
| 109–120 | 0 | 12 | 0 | Frames, fields, contact and height examples |
| 121–129 | 0 | 9 | 0 | Tensors, twists and dyadic costs |
| 130–136 | 0 | 7 | 0 | Signs, frames, sections and septic |
| 137–142 | 0 | 6 | 0 | Marked divisions, flags, determinants |
| 143–146 | 0 | 4 | 0 | Inertia models, local indices and sieve examples |
| 147–151 | 0 | 5 | 0 | Octic, mixed/empty, signatures, signed action, Artin |
| Total | 0 | 64 | 0 | Execution status only |

### Reproducible finite evidence

Independent worker programs ran as `python3 -B -O NAME.py` with exit 0, separate `logs/NAME.log` and `logs/NAME.exit`. SHA-256 of each program follows.
- `octic2.py` — `aab246aecfa6b6b4ff258089946c5513dab098e6d9b60cafd9054bf16b706e67`
- `mixed.py` — `be4701471c68ea216f422318b8049dee758dca6eb1c849276811707b39e82b15`
- `tower2.py` — `a786aca8ce067b17bb533660a1c8f0586b7e63c3f04ccc503d8e377135222026`
- `cert2.py` — `b18372356bffbfc5e9f0feabcf2198c674fb5232b2ef59f3d0affee73cd10bda`
- `edges.py` — `4c609da024dd859ba0eaf1bf2fc4bb013a13f64fbae3a0bc195e2633d80b2cb5`

**Octic (147:72–76,149:73,151:80–90).** Use $x=1-6z^2(1+z)$, $d=(1+z,2-x,(3-x)/2,(4-x)/3)$, $g=(x-z)\prod d_a$, $T_j=[\sqrt g]_{\le j}$ with constant one, $Q=(18481,353,21649,2113)$ and $S=(2,3,5,7,11,13,17,23,31,73,109)$.
Take least nonnegative CRT solutions $(c,b)\equiv(0,q)\bmod q^2$ for $q\in Q$, $(-2^{28},0)\bmod 2^{33}$, $(0,-p^8)\bmod p^9$ for odd $p\in S$. Let $M_0$ be the product of moduli, $h=1+2^{96}M_0$, $A=2hz^8+czT_6+bT_7$, $B=cz+b$.
Take the primitive part $f$ of $(A^2-gB^2)/(4z^8)$. A separate series expansion and resultant give descending coefficients modulo $1000003$ of `857617 27504 592940 616512 657645 91951 688475 715288 884018`. $B$ is coprime to $f$, so $w=-A/B$ gives the sheet.

Sturm gives no real roots. All four contacts are Eisenstein, all $q\equiv1\bmod16$. Frobenius shapes at 41 and 59 are $(1,2,5)$ and $(1,7)$, giving $S_8$ with transitivity. After scaling by 16 at two and $p$ at odd $p\in S$ the monic reductions are $t^8-t$ and $t^8-1$ respectively. $t^8-1$ fails separability at two.
The second largest Smith invariant of the Bézout matrix of $f',8f-zf'$ strips to one away from $S\cup Q$. Two projected losses would give corank at least two, including at infinity. The cover discriminant is supported on $S$ and the scaled discs give local squares there. This supplies $A_K=C_8^4$ and ordinary unramified signs. Uniform eight-cycles and transpositions also give the $A_7$ extension over the degree-16 lift.
The sign-difference pairs at 29 use residues $(8,13),(8,21)$ and at 163 use $(20,95),(20,114)$ with a third fixed root available. The joint Artin calculation below supplies a separate generation test.

In place order $(29,8),(41,18),(59,5),(71,41),(83,20),(89,3),(97,67),(101,54)$ the following rows use discrete logs modulo eight relative to GP primitive roots in $Q$ order, Legendre bits for $d$, then the $x-z$ bit.
```text
3456 0010 1
4641 1011 1
5336 1011 1
5774 1010 0
5446 0111 1
3165 0000 0
5003 1111 0
7513 1001 0
```
Each residue is a simple degree-one place on the sheet. The third cyclic coordinate differs from v151 by an odd unit. The first eight columns have determinant $-473$, the binary relation space is generated by `000011111`. Replacing the last place by the first drops binary rank to seven.
Generation modulo doubling implies generation of the finite 2-group. With the local proof, this gives the submitted ordinary quotient $\mathrm{Cl}(K)\twoheadrightarrow C_8^4\times C_2^4$. Enumeration gives torsion sizes $256,1,4096,65536$ for orders $2,3,4,8$ and the same sizes modulo those orders.

**Additional controls.** `mixed.py` rebuilt both degree-18 sections using GP series, norms and full Sylvester Smith factors. Both give $v_{19}(\mathrm{disc}f)=10$, $(1,2,15)$ at 47, and an 18-cycle at 167 (mixed) or 59 (empty). The stripped second factors are one.
At $397,2377,3169$ the mixed orders are $2,3,6$. The polynomial discriminant valuations are $9,102,51$. At 397 a dependent perturbation has residual gcd degree nine versus zero for the transverse digit. For the nonic the good shift gives three real roots, negative discriminant, $v_{397}(\mathrm{disc}f)=8$, shapes $(9),(1,8),(2,7)$ at $19,157,29$. Omitting the shift gives one real root and positive discriminant.

`tower2.py` enumerated ordered placements on eight letters. For blocks $(8),(1,7),(2,6),(4,4),(2,2,4)$ the eight-cycle orbit gcds are $1,8,4,2,4$ and surviving bits per sign are $0,1,1,1,2$. Swap gcd is one, rising to two for the excluded singleton partition. For $(2,6)$ swap-sign relations have rank two across blocks, one with only a single place.
`edges.py` enumerated even permutations at $m=3,\ldots,8$. On the $m-1$ remaining letters $[H,V]$ and $[H,V_0]$ have dimension six at $m=8$ for $H=A_7$, with $V_0$ the zero-sum space. $|A_7|=|A_7'|=2520$, whereas $|A_3'|=1$. The supplied v150 six-letter model gives orders $1,36,18,4,36$ in its printed order.
`cert2.py` used compound companion matrices and character sums for 089. Traces $(6,6),(1346,242)$, resultant support $\{2,3,7,13,17,43,67,73\}$, 25 candidate primes, both curves covered. Omitting the 103 row loses $(p,i)=(2,2)$ and $(62313599729,1)$. All four 145 CRT rows satisfy their congruences. `edges.py` independently obtains $M(1152)=96$.
For 134 the septic at 229 has five signed words $9,0,11,1,12$ (low bit first), yielding ordinary ranks at least $4,24$ for root and splitting fields. In 135 the degree-32 verifier tests inertia lengths $32,2,19$ at $101,103,107$ and sign words at $65537$. These finite constructions use local tests distinct from the asymptotic prime cutoffs.
<!-- END NEUTRAL -->

## Bugs / Qualifications Caught · hold until the blind result is frozen

### 1. LOAD-BEARING PROVED

**EXACT-COMPUTED [theorem | unchecked | finite_test]** `exec: true`. For exactly the pinned manifest the optimized replay has the exit vector above. For the displayed octic and GP character convention, `octic2.py` computes the local tests and determinant $-473$. The duplicated-place control fails generation. These observations cover only the stated finite computations within this lineage.

**[implication | unchecked | class]** `exec: false`. For any finite abelian quotient $B\twoheadrightarrow A$, reduction modulo $a\ge1$ is onto and $|B[a]|=|B/aB|$ by kernel and image. Thus the quotient in 151:23–35 implies the displayed lower bound. No analytic checkpoint acquires audited-premise status here.

### 2. CONDITIONAL / PARTIAL / NUMERIC

**P1 · Missing admitted determinant input [implication | unchecked | class].** 116:45–57 derives the local length but takes model agreement from 030 and the global upper inequality in (3) from 032. Neither belongs to 078–087. Setting $f=1$ removes varying rows and still requires the upper inequality on the full product of dimension $2g$. The elliptic test at 116:61–63 cannot supply it.
Path through 117:55–61 → 136:25–32 → 143:26–38, 147:68, 148:58, 149:15, 150:46 and 151:34,50–52. Also 122:43 and 124:73–75. 151:67 starts the height import at 117. Supply the global estimate with the stated normalization and constants or independently prove the $c_1W$ floor for the restricted saturation use. The theorem itself remains undecided by this dependency check.
The witness $43\mathbb Z\subset\mathbb Z$ passes every prime through 41 yet has index 43 (`edges.py`). Thus the extra index bound matters. 136:46–57 explicitly stops the septic at 41. Its odd evidence tests $v_p(N)=1$ and nonzero $[N/p]P$ on good fibres. Keep that finite scope.

**P1 · Computation binding.** All 64 claim records say `exec: false` and are `qualified`. The analytic implications may be presented with `exec: false`. Split out as `exec: true` the finite certificates needed for unconditional instances as presented. In particular 089:8–18,36–68,79–83 needs the exact traces, gcd support and nonsplit coverage (v089:10–52,80–92). This propagates to the explicit option at 100:14,50. The separate four-prime test at 088:53 cannot replace it.
Bind the exact instances at 094:57–64, 100:75–81, 134:49–68, 135:56–65, 136:46–57 and 145:65–74 to their respective verifiers. At 147:72–76, 148:62–69, 149:73–75 and 151:80–90 the finite fields depend on coefficient construction and exact arithmetic. The closing `exec: false` needs an explicit scope split. Retain the new instances separately from the large-degree statements.
For the octic, v151:68–97 checks the places and rank. Unramifiedness requires the separate local argument of 134:32–34 and 147:72–74 with v147:124–139. The norm Smith test and sheet checks above corroborate both pieces. No assertion of the large-degree linear image at $m=8$ follows. The degree-18 powered example uses $n=9<4g_C+4=28$ and verifies simplicity directly.

**P2 · Dependency metadata.** `requires: []` at 115,116,130–146 coexists with explicit prose imports, e.g. 130:34–43 needs 115 and the symmetric permutation hypothesis at 130:4, and 136:25 needs 117. 151's list omits the indirect determinant input. Use the mapped routes and bind proof lines before promotion. The index summaries preserve the separate examples and limits.
**Other upstream jumps.** Quarantine the 056-dependent consequence at 091:66–70. At 112:41 only the density variant references 077, with a theta argument given there. The marked route uses 119. At 100:50 replace 071 directly. Write $b=ac$ with $a$ the product of primes $>3$ occurring once. If $a<B^{3/4}$ then $c$ is powerful times a divisor of six. Using $c=d x^2 y^3$ gives $O(\sqrt{B/a})$ choices, hence $O(B^{7/8})$ bad denominators. The full box adds a factor $O(B)$. Check the representative-count version of 086 at 100:55–61 before using $C/2$ across twists.

**OBS-W3-MODEL.** 100:67–73 and 124:81–87 require (O) with constant $a$ and the canonical-form dictionary for the full archive transfer. Their proposed thresholds are $16a\max(1,H_AU,M)$ or higher, with ceilings bounded respectively by $(2D)^{2^{26}(g+1)^5}$ and $(2D)^{2^{25}(g+1)^5}$ for $D=[L:\mathbb Q]$ in the stated ranges. The imports 033/036 receive no credit here.
For integers $s\ge1$, $B_*\ge16\max(1,U)$ gives $\lfloor\sqrt{B_*s}\rfloor\ge\sqrt{B_*s}/2\ge2\sqrt{Us}$, also true at zero. `tower2.py` checks the integral comparison. Extending to real $s=1/64$, $B_*=16,U=1$ gives $0<1/4$. A model-level identification and proof of (O) are still needed.

**OBS-W3-CLASS.** 144:58–75 and 151:35,94 leave the ordinary kernel untouched. For $x^2+23$ the single index two cancels with the cyclotomic intersection, while PARI certifies $\mathrm{Cl}=C_3$. An upper bound for $\mathcal B[a]$ is missing. Even abstractly $C_4\to C_2$ kills all 2-torsion on restriction. The quotient need not split. Neither OBS label occurs literally in the scoped chain. These are interface assessments.

**Anti-Goodhart scrub.** Read the CPs, verifier bodies and corresponding index entries throughout 088–151. AST inspection in `cert2.py` found no Python `assert` or `__debug__` dependence or literal self-comparison. No verifier rested solely on a receipt digest or a static success string. Fixed vectors and target answers occur alongside arithmetic. The following limits apply even with successful exits.
- v098:7–17,28–30 compares numerical heights at fixed precision. v103:36–50 solves a floating LP with tolerances alongside exact ranks and determinant. Require separate exact reasoning for the universal inequalities.
- v139:10–12,27–30 maximizes only on Boolean inputs. For a contraction matrix $\mathrm{diag}(x,y,x-y)$ that grid attains two, while $(1,2)$ gives three. The supplied example at v139:39–43 has a matching output-dimension cap. Use polynomial minors for a general maximum.
- v143:37–45,58–61 encodes a common sign list for two marks and tests the coefficient sum. This covers the shared-pivot examples. In odd degree the square test in 143:49–55 retains $(1,1)$ for pivots $(1,1)$ on the consecutive quartet. Changing to pivots $(1,4)$ eliminates it (`tower2.py`). v150's six-letter group at 150:66 lies below the stated $m\ge7$ range.
- v148:134 intentionally feeds a square back to its own transverse test. The independent test with a digit sharing a factor above checks a nonzero perturbation. v151:87–88,97–104 forces the ninth relation by sheet parity and first-eight rank. The relation enumeration is a consistency check only.

### 3. HUNCHES & UNEXPLORED BRIDGES

**HALF-PROOF [implication | unchecked | class] · Prune 136 from tower maximality alone.** In 143:26–36 and 150:46–48 let $D$ be the actual closed translation subgroup over torsion. Integer density makes $D$ stable under $\widehat{\mathbb Z}$, hence a product of its prime projections.
If the branch-inertia normal subgroup projects onto the special linear group as claimed, choose a lift acting by $-I$ simultaneously on odd slots and by identity at two. On $D$ its commutator is $(-2d_{\rm odd},0)$. Multiplication by $-2$ is invertible on every closed odd projection, including proper ones. Thus all actual odd translations die.
130 still supplies the doubled dyadic kernel and all even bits. With 134, the matching argument could then identify the unramified fields using no odd index cutoff. Check normal generation over both bases separately. This does not recover full odd columns, Gram bounds, saturation, 137's exact degrees or 143:47's denominator exclusion from a proper odd image.

### 4. FAILED / REFUTED / NEGATIVE REGISTER

**[counterexample | unchecked | instance]** v125:78–79 says “degree eight on every lattice.” 125:15–19,59–65 minimizes over lattices. On a symplectic pair $e,f$ take $\Lambda=T+\mathbb Z_2 e/64$. The level-four special kernel contains $e\mapsto e+4jf$, fixing $f$ and the complement.
Modulo $T$ the cyclic lines generated by $(1,4j)\bmod64$ are distinct for $0\le j<16$, since the first coordinate fixes the unit. Even stability costs index at least 16. `tower2.py` enumerates these lines. Replace the banner by “least degree eight over all lattices.” The minimum itself is unaffected.

**[counterexample | unchecked | finite_test]** v140:27–29 builds $4+12=16$ vectors. The condition `rank2(V[:-1])==16` is impossible for 15 rows. The positive rank test remains informative. For a same-size negative control duplicate the first row in the last position. `edges.py` gives ranks 16 and 15.

**Harness qualifications.** Retained first attempts `octic.py` (content normalization in characteristic two) and `cert.py` (decimal conversion limit) failed before completion. Corrected versions normalize before reduction and raise the conversion limit for the computed integer. The first tower draft printed an impossible signature, an unpadded trivial action and an illustrative literal count. The retained replacement `tower2.py` uses valid signatures, padded actions and computed sign ranks, cross-checked by `mixed.py` and `edges.py`. No supplied input changed.

### 5. DO-NOT-REDO & KILL CRITERIA

Do not infer an infinite image from finite traces, use one place per prime, drop real inertia, turn a quotient into a class upper bound or use the one-root layer independently in all conjugates. Preserve the raw inputs. The one-file mandate excludes errata and ledger edits.

#### Top Five Attack Points for the blind Carbon/Fable referee

1. **146:27–44 → 147:52–64.** Check projection to the binary norm, jets at infinity, coprime eliminant and unconditional exceptional-direction primes. If two losses evade detection or prior-prime losses cease to be summable, withdraw exact genus realization.
2. **109–112,115:42–57,130:30–45,131:38–56,132:23–44.** Reconstruct connectedness, affine twist counts, the all-prime cutoff and the three-root cancellation. If a paired layer or independent sign is missing, isolate the resulting image defect before invoking any tower formula.
3. **116:43–57 → 117:37–61 → 136:25–42.** Derive the global determinant inequality from admissible inputs and check the different and the degree factors. If unavailable, hold saturation, Gram and full odd image separately and test the narrower commutator route.
4. **143:22–55,144:33–49,147:72–76,151:80–90.** Rebuild the octic from CRT, check local square classes even at nonintegral places, the conductor list and Artin span. If any inertia remains or joint rank drops, withhold that ordinary quotient. A failed denominator argument alone has smaller scope.
5. **148:28–58 → 149:36–69 → 150:36–62.** Test empty-list transitivity separately, powered contacts, real chamber, common discriminant character, all conjugate inertia and perfect derived group. If a nontrivial inertia power meets the even stabilizer, withdraw the corresponding alternating lift.

```yaml
completion_record:
  proved: "[theorem | unchecked | finite_test] All pinned optimized replays exited zero. The octic matrix in the stated basis has determinant -473."
  open_assumptions: "The full determinant input, analytic DAG and execution split require review. Model transfer and the ordinary class kernel remain open."
  hunches: "Killing the actual odd translation subgroup may suffice for tower maximality without saturation."
  refuted: "The universal lattice banner in v125 fails on the denominator-64 lattice. The deleted-row guard in v140 is vacuous."
  do_not_redo: "Do not promote a replay or quotient to a universal result. If a local inertia test fails, hold that quotient."
  research_leverage: "MEDIUM — separates finite genus evidence, tower maximality and the stronger height-dependent claims."
  audit_needed: "Freeze a blind independent pass on the neutral DAG before comparing findings."
  next_attack: "Supply the normalized determinant bound in 116 or separate the inertia proof from the full odd-image assertion."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
```
