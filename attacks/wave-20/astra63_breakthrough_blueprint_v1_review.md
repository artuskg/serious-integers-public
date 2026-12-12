# Wave 20/21 · Independent architecture review of Blueprint v1

**Decision: keep all three attacks, change their interfaces, add a fourth.** Gate C **0/6**. Stage 1, paper only, 12 December 2026.
Basis: v1 §§1–3, Neon checklist, research charter, archive source, `716421e` (twists), `a515b6f` (poles, cores, audit).
Late input `af0a62b` is useful for deconfliction, not adopted. No new execution, retrospective promotion or clean-room feedback.
Throughout, **derived** means a paper argument here, **reported** means the cited lane's scope, **target** means not proved.

## 0. Change the dependency graph before assigning work

1. The archive already requires quasi-compactness. The missing problem is a comparison theorem, not permission to amend a predicate. §1 gives a quantitative orbit test even without quasi-compactness.
2. A good integral row and good simultaneous rounding are different objectives. Put the *marked* one-dimensional response quotient beside the *unmarked* family of kernel quotients. §2 gives an exact common test.
3. A pole of a virtual ratio, propagation of a hypothetical pole of a genuine twist, and exclusion of genuine poles are three different conclusions. Use the same companion matrices but different success tests (§3).
4. Make the exceptional inputs themselves generate modular conductors. §4 gives two explicit transfers, one keeping **both** depth-four signs and the whole earlier loss, with no quartic-tail assumption in that implication.
5. Do not equate a paper reduction, a finite replay, an independent audit, a literal archive implication and a universal theorem. In particular the six anchors are not the six examples in their benchmark column.

## 1. Attack I — first control the model, then price the actual mark

### 1.1 A premise to delete and a sharper replacement [derived]

`LangSilvermanConjecture` 221–245 explicitly says smooth, separated, **quasi-compact**, with identified generic fibre.
Lines 270–273 impose surjectivity and locally quasi-finite extensions of all positive multiplications; a group law on the model is **not** part of this predicate.
Lines 335–342 test semistable **or proper** models, separately from eventual smooth places, bad support and relative height.
`BogomolovMiyaokaYau` 147–161 instead tests proper flat curve models, dualising generators and stability. A punctured non-quasi-compact abelian model is a counterexample to neither file.

**Orbit-cost lemma.** Over a mixed-characteristic DVR with perfect residue field of characteristic $p$, put $e=v(p)$, $v(\pi)=1$.
Let $X$ be a smooth separated model of a $g$-dimensional abelian variety with nonempty special fibre, possibly only locally of finite type.
Let $f:X\to\mathcal N$ be the generic identity extended to the Néron model (glue on opens). Suppose $u:X\to X$ extends $[p]$ and is locally quasi-finite.
Pass to the completed strict henselization for geometric components; use the base change of the existing $f$. For a component $C$ put
$$c_C=g-\dim\overline{f(C)},\qquad j_C=\operatorname{ord}_C\det(df),\qquad m_0=1,\quad m_{n+1}=\min(2m_n,m_n+e).$$
Write $C_n$ for the component dominated by $u^n C$. Then
$$j_{C_n}\ \ge\ c_C(m_n-1),\qquad m_n=en+O_e(1).\tag{I}$$
No group law, inverse or section of the power map on $X$ is assumed.

*Proof.* Flatness and separatedness give $fu^n=[p^n]f$. Smooth special components are disjoint of dimension $g$; local quasi-finiteness gives dominance onto a component by dimension on a finite-type open.
The Jacobian is generically invertible; its divisor is vertical. If $f(C)$ is dense in a component, the inclusion of vertical DVRs in the same function field is equality, so $j_C=0$.
Two lifted points of $C$ with the same special $f$-image differ in the target formal group at depth at least one. Multiplication by $p$ has linear term $pI$ and remaining terms of order at least two. After $n$ steps the images agree modulo $\pi^{m_n}$.

Near the generic point of $C_n$ dilate the **target** successively along the reduced closure of the current special image, restricting to its smooth locus. Initially the target is $\mathcal N$.
At each step of special codimension $b$, choose local normal coordinates $x_1,\ldots,x_b$; the new chart adjoins $x_i/\pi$. The map lifts on an open about the generic point since all $x_i$ vanish on that reduced component.
The new target is smooth (Mayeux–Richarz–Romagny, *Néron blowups and low-degree cohomological applications*, §2). Wedge the normal differentials to see the cost $b$; division by $\pi$ loses at most one digit of agreement.
After $i<m_n$ steps the lifted special image of $u^n C$ is still constant on fibres of $f|_C$ on a dense open: lift closed points by smoothness and apply the preceding congruence there.
Consequently its dimension is at most $g-c_C$ by fibre dimension; dominance gives the same bound for the image of $C_n$. This uses no separability of the special image map.
Thus each of the first $m_n-1$ steps costs at least $c_C$ if positive; the residual Jacobian order is nonnegative. This proves (I).

**Subcritical axiom for a larger category:** for each geometric component require $\liminf_n j_{C_n}/(en)<1$. Then all $c_C=0$, so all $j_C=0$.
For the **multiplier alone** one such component at each place suffices: a nonzero regular generic top form is invariant, and its local allowed enlargement over the Néron lattice is exactly $\pi^{-\min_C j_C}$.
Indeed the order on each component is the Néron scalar order plus $j_C$; there are no horizontal poles. With nonempty fibres and finite support the added global degree is $\sum_v\min_C j_C\log Nv/[K:\mathbb Q]$, not the degree of the largest chart.
On full point-dilatation chains $j=gR$; for $R>e$ the linear term identifies the leading nonzero digit at depth $R+e$ under $[p]$. The slope $g$ matches (I) at codimension $g$, already 1 on an elliptic curve.
This is a sharp local slope test, not a uniqueness assertion about arbitrary noncompact models. It bounds **excess** for fixed generic data, not $h_N(A)$ as $A$ varies.

**Archive consequence.** Quasi-compactness gives finitely many components and bounded $j$ at each place, hence (I) gives zero everywhere. The map is étale, and an open immersion by separated birational quasi-finiteness over a normal target (Zariski's Main Theorem).
A positive-dimensional unipotent radical would contain a geometric additive line killed by $[p]$, contradicting quasi-finiteness on a nonempty open of any component. Conversely semiabelian reduction gives locally quasi-finite multiplications on the Néron model.
For the proper arm, the map is proper and surjective by generic density; the smooth proper source has connected geometric special fibre by Stein factorization, hence irreducible. The same DVR argument gives order zero and now an isomorphism.
Thus the *model* multiplier test reduces to the Néron one when applicable. This does not prove the separate valuation-ring comparison, any bound on the common height or Lang–Silverman itself.
Adversarial checks: ramified $e>1$, punctures deleting the identity, translated components, inseparable residue maps, and dropping local quasi-finiteness (a single dilatation can then contract). Recheck (I) independently before adoption.

### 1.2 Marked relation or priced failure, not just another lattice

`974e3c9` §2.2 proposes KS-1–5; these are not five theorems of the cited question. Use multiplicative log data, not an ordinary derivation killing integers.
KS-1 is scalar neutrality, KS-2 requires the actual exact sequence at unramified poles, differents and infinity. Split KS-3 into kernel, construction and slope: the last already asks for the hard small section.
KS-4 needs the primal projection **and** repulsion; KS-5 needs reflection **and** a genuine signed estimate. Self-adjointness and a functional equation alone do not buy either estimate.
Keep pointed two-ghost transfers or correspondences between different integral charts. A multiplicative section and retraction that simply induce endomorphisms of the original order re-enter the Frobenius obstruction; infinite rank alone is no escape.

Fix the coordinate, field, tensor exponent $m$, line $D$ and target $I_m=((\mathcal O+u_n\mathcal O)^{-1}\mathfrak D^{-1})^m$ before optimizing.
For nonzero $x\in D\cap I_m$ the three charges in $m^{-1}\log\|x\|_m$ are
$$h(u_n)-D_L+\frac{\log N((x)I_m^{-1})}{m[L:\mathbb Q]}+\frac{\max w_\sigma-\operatorname{avg}w_\sigma}{m},\quad w_\sigma=\log|\sigma x|+m\log^+|\sigma u_n|,$$
where $D_L$ is normalized log discriminant. The last two charges are nonnegative. A trace, determinant or mean is not the maximum.
Require a map from the external image to this intersection, kernel on the **mark**, cokernel ideal, and compatibility with normalization. Tabulate the marked primitive vector before extension, after extension, and after transport back, in both tensor orders.
Charge jet multiplier, divided powers, different, trace and all other primes once. The compulsory sign is a budget in aggregate; a positive residual ideal order is **unspent** different.
Test $3^3\parallel13^{16}-4$ and $5^3\parallel47^{16}+4$ with the pole chosen. The raw four points see neither new prime. Adding the half-mark can still give zero first-order class where normalization has length one.
At $s=2,\delta=\sqrt2$ over the ramified dyadic ring the first determinantal valuation is 2, not 3. Demand the entire Smith filtration **and the marked column in it**.

### 1.3 Two distinct arithmetic bottlenecks

On $z_0=16/c$, $B=r^8$, $c=r^{16}+16$, odd $r\ge3$, use `f2965f2` §§1–3 **conditionally**. This is not the negative-coordinate all-depth calculation of `e9c75a2`.
Put $T(n)=\prod q^{\lfloor v_q(n)/2\rfloor}$ and $L_8(c)=\sum_{q^k\parallel c}(7k/8-1+\gcd(8,k)/8)\log q$.
The favorable fourth-power price requires
$$\ell=L_8(c)+\min_\pm\log T(B\pm4)\le(2+o(1))\log r.$$
It is **not** a search for a better vector inside a product-formula optimum. The $3/448$ gain is on an infinite tensor-order comparison, only from $c$ at odd primes; there is no universal saving.
The $2\sqrt2$ total transfer needs compatible continuations, the old mark and odd dyadic order. It need not preserve a line. Otherwise restore clearing per power. A maximum over simultaneous branches is not their sum.
Do not restrict a density theorem on $B$ or on totals to eighth powers. Even fixed-prime removal (`af0a62b` B3, pending) leaves mobile losses; its displayed $25/28$ is a **necessary** large-divisor mass, not a frequency estimate.

For prime starts $(p,1),(1,p)$ the signed section counts 223/256 both, 235/256 either, are finite. Separate $F_+=2p^4-1,F_-=p^4-2$ and $G_+=(4p^8-4p^4+17)^2-288$, $G_-=|p^{16}G_+(1/p)|$.
With full earlier simple mass the power-32 sufficient thresholds on $\log_p T(G)$ are $77/16,69/16$; the rational direction alone gives $5/4,9/8$. The arbitrary-power sign boundaries are $5,9/2$. Keep strict margins.
The hard plus range in $G_+=s y^2$ is $p^{77/16-\epsilon}\le y\le p^{15/2+\epsilon}$ with $s$ squarefree. The minus sign has a different first coordinate. Fixed-$s$ Pell estimates alone miss both.

**New direct route [derived reduction].** Use fixed quartic norm fields, not a varying Pell field alone. For $\alpha^2=-16+12\sqrt2$ the radicand has norm $-32$ over $\mathbb Q$, hence is nonsquare and $[\mathbb Q(\alpha):\mathbb Q]=4$.
Then $G_+=|N(2p^4-1-\alpha)|$, $G_-=|N(2-(1+\alpha)p^4)|$; also $c=N_{\mathbb Q(\zeta_8)}(r^4-2\zeta_8)$.
Outside the finitely many discriminant, content and index primes each dividing prime picks one degree-one root. In these affine forms the coefficient of the field generator is a unit there whenever the norm vanishes.
In a dyadic block $n\asymp X$, extract the ideal square of norm $T_{\rm good}^2$ for $T_{\rm good}\asymp Y$, where the subscript omits the fixed bad primes.
Use fixed ideal-class representatives and units to write the element as $\eta\xi^2$ in fixed fractional lattices, with $|\sigma\xi|\asymp Y^{1/4}$, $|\sigma\eta|\ll X^4/Y^{1/2}$: principalize the root ideal up to a representative and balance its generator.
Three independent rational linear functionals killing the $n^4$ coefficient impose three exact equations on $\eta\xi^2$; the fourth coordinate must be a fourth power after the affine shift.
Target a determinant bound on these simultaneous equations after dyadic subdivision and reduction modulo auxiliary primes **retaining fourth-power residues**. Bound exceptional ruled components separately; compare against the relaxed free-coordinate count.
Demand $o(X/\log X)$ exceptions for prime density, $O(X^{1-\delta})$ for a power saving; reinsert fixed primes and earlier losses. Quartic Q4, even if accepted, is not a degree-16 theorem. §4 gives a different pointwise route.

## 2. Attack II — one family of flags, two independent estimates

### 2.1 Correct the object first

`a515b6f` §§2–3 corrects `0b30c36` 4.1. For a normalized rational elliptic newform of exact squarefree level, $S_{ac}\subset S_\infty$ are **primal** integral lattices. The Petersson dual inclusion reverses.
The literal dual pairing minimum is **1** by primitivity. On either primal lattice projection onto $f$ has image $m_f^{-1}\mathbb Z$ using the full complement, B01 and squarefree congruence, including 2.
With the unaveraged Petersson integral the least positive pairing magnitude is $\delta_f=\|f\|^2/m_f=\operatorname{area}(E_{opt})/(4\pi^2)$.
On correctly signed semistable Frey triples this is comparable to $(1+\log(c^2/(ab)))/c$. The raw curve need not be optimal: area multipliers 2, 2, 4 in the three R4 tests.
Thus **primal repulsion on this locus** is equivalent to qualitative rational abc without rounding. It is not proved, not printed abc, and the reverse implication has not been extended to every newform.

On a fixed generating support write $Y$ for the full coefficient map, $Y_-$ for the complementary rows, $L=\ker Y\cap\mathbb Z^m$, $L_-=\ker Y_-\cap\mathbb Z^m$.
For $D=\operatorname{dist}_1(f,\operatorname{row}Y_-)$, primitive response $r=m_f$, and least nonzero and primitive heights $t,\kappa_1$,
$$r/D\le t\le\kappa_1\le r/D+\mu(L),\qquad r/(2D)\le\mu(L_-)\le r/(2D)+\mu(L).$$
The second lower bound projects onto the response line. For the upper bound move a real point to the nearest multiple of $r$ along a real norm optimizer, then round inside the resulting translate of $L$.
On `ef917bc`'s adaptive one-cusp support $D=N^{2+o(1)}$; real width alone never prices $r$. Bounding $\mu(L_-)$ alone **does** price it; that is a stronger, marked radius problem.
A small unmarked radius cannot certify that price: the 37 tilt keeps $L$ fixed and has height 99,865. A single primitive height-one point also does not cover all centres.

### 2.2 An integral image versus section-volume test [derived]

Clear row denominators. For **any** integral full-row-rank $g\times m$ matrix $Y$, set $K=[-1,1]^m\cap\ker Y$.
For $k$ integral extra rows $Z$ independent modulo $Y$, write $A=[Y;Z]$, and $\Delta(M)$ for the positive gcd of the full minors of $M$.
Then the exact projected-volume invariant of `4beb839` §2.2 is
$$\mathcal A_k(Y)^k=\sup_Z\frac{[\mathbb Z^k:ZL]}{\operatorname{vol}_k(ZK)}=\sup_Z\frac{\Delta(A)}{\Delta(Y)\operatorname{vol}_k(ZK)}.\tag{II}$$
Indeed the image projection $A\mathbb Z^m\to Y\mathbb Z^m$ has kernel $ZL$. Apply index multiplicativity in the ambient coordinate sequence.
On $E=\operatorname{row}(A)\cap\ker Y$, $Z$ is invertible into $\mathbb R^k$ and kills the other kernel directions. Its determinant cancels between projected covolume and projected body. Every rational extension occurs by clearing denominators.
For $Y_-$ and $Z=f$ this is exactly $r/(2D)$ **for this extension**, not necessarily the supremum. Use all $Z$ over $Y$ for the rounding wall.

**A tractable intermediate-rank surrogate.** Set $b(M)=\sum_I|\det M_I|/\Delta(M)$, the normalized absolute basis sum. For each extension,
$$\frac{b(Y)}{2^k{g+k\choose k}b(A)}\le\frac{[\mathbb Z^k:ZL]}{\operatorname{vol}_k(ZK)}\le\frac{b(Y)}{2^k b(A)}.\tag{III}$$
Proof: the image of the cube under $M$ has volume $2^{\operatorname{rank}M}\Delta(M)b(M)$ by the zonotope formula. The central fibre above zero in the $Y$ image is $ZK$.
It maximizes fibre volume by symmetry and Brunn–Minkowski. At radial fraction $t$ fibres contain a translate of $(1-t)ZK$ by convexity. Average $g t^{g-1}(1-t)^k$ to obtain the reciprocal binomial factor.
Thus for $1+g/k=N^{o(1)}$ the normalized minor test is equivalent at subpower scale. For small $k$ it is sufficient only; use (II), not an omitted binomial loss or an assumed typical projection. For $g=0$ the two bounds coincide directly.
Target $b(A)\ge b(Y)N^{-o(k)}$ uniformly in the bulk. Seek it by summing **all** Schur-complement minors over pivot charts, recording the gcd separately. For a fixed $g$-pivot $P$, each completion by $k$ columns contributes
$$|\det Y_P|\,|\det(Z_J-Z_P Y_P^{-1}Y_J)|,\quad J\cap P=\varnothing.$$
Summing over pivots counts each nonzero full minor at least once and at most $\binom{g+k}{k}$ times. Pay that multiplicity; do not assert it is constant.

### 2.3 What a local tree must predict

Factor $[\mathbb Z^k:ZL]$ locally by the lengths of $\operatorname{coker}(Z:L_\ell\to\mathbb Z_\ell^k)$. The length equals $\sum_{j\ge1}\dim_{\mathbb F_\ell}(\ell^{j-1}C/\ell^j C)$ for that cokernel $C$.
A count of ring maps mod 125 does not compute these layers. Demand a functor from a **marked** deformation and degeneracy diagram to the image sequence, with explicit error in total log length per quotient rank.
Stress with identical cotangent spaces and distinct lift trees, then identical orders and changed evaluation frames. Scaling $Z$ changes the local index and archimedean volume equally, and rebasing $Y$ does not change (II).
A successful globalization bounds $\sum_\ell\operatorname{length}C_\ell\log\ell-\log\operatorname{vol}(ZK)$ by $o(k\log N)$, not by a multiple of the unknown modular degree. Node tangency paid by $h(t)$ needs an independent bound on that height and on simultaneous nodes.

`8ec7dca` B1 protects the $C$-cusp rectangle of depth $\lfloor(B-T+C)/C\rfloor$, $T=2^{\omega(N)}$, with $d_U\mid m_f\mid C d_U$. This is not a width-weighted window. Do not divide the integral Walsh system by $T$ at 2.
The primal oldform index $I=[S_\infty:S_{ac}]$ is divisible by $p^{g(N/p)}$ for each $p\mid N$ via $h(pz)\mapsto h(z)/p$. In common coordinates $H(U_A)/H(U_X)=\sqrt{\det(AA^t)/\det(XX^t)}/I$ for the two expansion matrices.
This affects the comparison but does **not** alone cause a radius inequality. `a515b6f` measures $R_k$, the height part **without** projected volume:
- 110: $I=1600$, lengths 32 vs 36; $R_1(A)^2=15/2>3929811/544574\ge R_1(X)^2$, despite a better coordinate deletion.
- 330: at rank 60 the all-cusp upper 2.3699 beats the infinity lower 2.4336. At 690 rank 76 the brackets overlap. No monotonicity for $R_k$; no comparison yet for $\mathcal A_k$ or $\mu$.

Compare natural, equal-label-budget and common refinements separately. Keep primitive old copies, packet discriminants, bad-index actions, image gcds and sign syndromes. Test the level-30 missing half, 37 tilt, and the Hadamard graph with first minimum one but radius $\ge\sqrt r/2$.
The $B+2g$ reduction gives a **sufficient** small core; a bad arbitrary core need not obstruct a wide support. On the actual support the projected-body criterion is equivalent up to polylogs; high ranks above $g\log\log(10N)$ are automatic under the packet-height bound.
`e9c75a2`'s five ternary rows are **adaptive all-cusp** witnesses, not one-cusp or every-centre bounds. Use $Bx\in2B\mathbb Z^S$ in the opposing image, not ambient parity.
`af0a62b` B4–5 separately reports sign cores, four more ternary rows including 2730k and 3570m, and 2534e **at most two**. Do not reassign that search. Test (II) there against genuinely different oldform indices.
Only the two 53130 triples are a matched pair here: $121+48234375=48234496$ and $15625+48384=64009$. The other levels are contrasts; 3360 is nonsquarefree and needs fresh local and cusp theorems.

## 3. Attack III — three uses of the same divisibility problem

### 3.1 The sharp barrier is for information, not arithmetic

Use the `716421e` §§2–3 notation **consistently**: finite-part entire spin companions $(U,V,H,Q_s,G)$ of degrees $(12,12,6,10,10)$, $UVH=Q_sG^2$ and $L_a=U/G=Q_sG/(VH)$. Here the six is **H**, unlike the numerator named V in the pole report.
Entireness of $Q_s$ separately uses the tetrahedral induction over the quintic base (Lane 2 R3 §4.1). The product $Q_sG$ already has a monomial presentation. Neither requires automorphy of the binary icosahedral doublet.
For a fixed even binary doublet, fixed Dirichlet twist and pole $\rho=\beta+i\tau$ of order $j$, $d=1-\beta$. The conclusions are two **escape limsups** on each height end, for every $\nu>0$:
$$\limsup R^{1-2\beta+\nu}M_\pm(R)=\limsup_{\pm\Im\lambda\to\infty}(1+|\Im\lambda|)^{1-\beta+\nu}J_\lambda=\infty.$$
Here $J$ counts the log-weighted raw Laurent polar coefficients at one location and $M$ sums their squares on the dyadic block. This is not holomorphy, zero density or a critical-line result.
`8d884ee` reports this for **strict** $\beta>13/15$. `716421e` constructs reciprocal abstract rows for $2/15\le d<1/6$ retaining multiplicative labels, supports, order cones and all fixed common-weight sieve moments.
At the endpoint on actual split indices the groups have order $q-1+O(q^{1/3})$; exact orders are on a different prime set. Exact reciprocity has superpolynomially close principal terms; restoring exact constants leaves tiny discrepancy. No actual reduction or analytic Euler system was produced.

Off a power-saving exceptional set of moduli for $d<1/6$, $H_\chi$ is nonzero for the relevant nonprincipal twists. Orders then require $g\ge j$, $v\ge g+j$, hence $G_\chi=V_\chi=V'_\chi=0$ at the **same point**.
The pattern $(g,u,v,h,q_s)=(j,0,2j,0,0)$ is allowed. The degree-(10+18) mollifier in `95bac47` must exploit coefficient dependence beyond this, not multiply two exceptional probabilities.
For the actual supports or the joint filters include the principal frequency, finite base twists and required inversions. Write $E(S)=\#\{ab=cd:a,b,c,d\in S\}$ in the character group.
For $0<d<1/7$, fixed $\delta,\kappa>0$, $E(S_q)\le X^{1-\delta}$ on at least fraction $\kappa$ of split primes in **every sufficiently large** dyadic interval suffices for the corresponding end. Use both lists for both ends.
Failure forces energy $>X^{1-\delta}$ on fraction $1-o(1)$ along a sequence for each $\delta$. Only at $d=2/15$ is $|S|\le X^{1/3+o(1)}$ forced; near $1/7$ the exponent approaches $3/7$ and energy $X$ need not be almost cubic.
Even ideal energy does not remove $10d-1<1-4d$ in the final mean comparison. A further jump needs a new principal-channel estimate.

Ford's shifted-prime divisor filter needs its own **joint split-prime** lower bound and window. Removing exact subgroups does not remove progressions, cosets with transverse noise or growing-rank approximate groups.
BSG with subpower loss does not promise bounded Freiman rank; near $6/7$ the initial loss can already be polynomial. Addition of discrete logs is not the map $n\mapsto n+hq$.

**Countertest [derived].** In any cyclic group of order $m=q-1\asymp X$ use $h=\lfloor\sqrt{\log X}\rfloor$, $L=\lfloor X^{1/(3h)}\rfloor$ and the $h$-digit box $S$ in base $L^2$ with digits $0,\ldots,L-1$.
Then $|S|=X^{1/3+o(1)}$, $|S+S|\le2^h|S|$, so $E(S)\ge|S|^3/2^h=X^{1-o(1)}$. No divisor of $m$ is needed.
For **any** $S'\subset S$ of size $X^{1/3-o(1)}$, all sums $a+Lb$ for $a,b\in S'$ are distinct by digit splitting, since $L^{2h}<m$.
If $S'$ lay in a rank-$d$ progression $P$ of size $X^{1/3+o(1)}$, these sums lie in the $(L+1)$-fold sumset of $P$, covered by $(L+1)^d$ translates of $P$ by subdividing each index interval. Fixed $d$ contradicts $|S'|^2=X^{2/3-o(1)}$.
The same test permits a subgroup in the progression. It refutes the asserted small bounded-rank extraction from these combinatorial data, **not** a theorem about actual zero supports. Test growing digits even on the filtered moduli.

**Alternative dispersion target [derived sufficient test].** Before any BSG step choose a nonnegative majorant $w_\chi\ge1_{S_q}(\chi)$ from mollified vanishing detectors. Set $D_q(a)=\sum_\chi w_\chi\chi(a)$ on actual units. Orthogonality gives
$$E(S_q)\le(q-1)^{-1}\sum_a |D_q(a)|^4.$$
Seek $\sum w,\sum w^2\le X^{\theta+o(1)}$, $\theta>\max(0,10d-1)$ near that limit. Allow $\le X^{2-4\theta-\eta}$ exceptional ratios, including $\pm1$, and bound the remaining $|D_q|\le X^{(1-\theta)/2-\eta}$ for fixed small $\eta>0$.
Indeed the exceptions cost $X^{1-\eta+o(1)}$ by the mass bound; Parseval gives $X^{1-2\eta+o(1)}$ elsewhere. This targets concentration **without** having to classify every approximate subgroup.
For a detector $|\sum d_n\chi(n)|^2$ the transform is $(q-1)\sum_{an\equiv m\ (q)}d_n\bar d_m$ on units, less any removed principal term. Products introduce coupled congruences. Clipping changes the formula: actually price the fourth moment or prove the unclipped second-mass bound.
Isolate exact equalities and short rational ratios, then use the nonzero shifts $an-m=hq$ before absolute values. A total fourth-moment budget $\ll X^{2-\delta}$ after dividing rowwise by $q-1$ also suffices. Compare with the multiplicative-label construction and a progression in a prime cyclic group.

### 3.2 A new analytic extractor: use near-kernels of two denominator maps [derived]

The genuine even doublet has complex conjugation $-I$, determinant $+1$, gamma $\Gamma_{\mathbb R}(s+1)^2$. $\psi^5(a)=6_s-4_s=\theta$ survives; the raw Laguerre energy in `0b30c36` does not.
Raw coefficients generate $L(2+3z/(1-z))$; the vertical mean square of $L'$ even on $2\le\Re s\le3$ forces infinite area. A saddle upper root one is not summability.
Use `a515b6f` §3.2 instead, writing $s=2+3z/(1-z)$ and $\gamma(s)=\Gamma((s+1)/2)^2$:
$$T_a(y)=4y^{3/2}\sum n a_n K_0(2\pi ny),\quad C_a(s)=\pi^{3/2}\int_0^{1/\pi} T_a(y)(\pi y)^{s-1/2}\,dy/y=\gamma(s)L_a(s)-B_a(s).$$
$B_a$ is the entire integral over the other half. For $b_j=[z^j]C_a(s(z))$, the repaired energy is $\sum j|b_j|^2=\pi^3\int_0^\infty x|T_a(e^{-x}/\pi)|^2dx$ with the supplied reflection and converse inputs.
A finite boundary pole maps to $z_*\ne1$; $1-z$ cannot remove it. The Dirichlet Cauchy bound grows only logarithmically after squaring. Do not assume Fricke to bound the untested half of a Fricke test.

**Weaker sufficient target:** $\sum_{j<n}|b_j|^2=o(n)$. It gives disk analyticity and, by Abel summation, $\sum|b_j|^2r^j=o((1-r)^{-1})$. Cauchy–Schwarz gives $C_a(s(rz_*))=o((1-r)^{-1})$, excluding even a simple boundary pole.
Reflection and the same untwisted Booker input then give automorphy, hence the stronger finite energy. This implication requires the genuine functional equation and the converse hypotheses, not just a formal sequence.

**Do not estimate the quotient directly.** Take $(D_1,D_2)=(G,VH)$, $(P_1,P_2)=(U,Q_sG)$ and one common damping $w=(3/(s+1))^A$ with $A$ exceeding the finite companion strip-growth exponents.
Form $d_i=wD_i$, $y_i=w(\gamma P_i-D_i B_a)$ on the disk. All are bounded analytic: use the entire Hecke factors with polynomial strip bounds and the bulk on $1/2\le\Re s\le2$; farther right use $y_i=d_i C_a$ in absolute convergence, not separate large gamma terms.
Stack the first $n$ lower triangular convolution matrices of $d_1,d_2$ into $T_n$, and the two length-$n$ jets of $y_i$ into $Y_n$. These are **undivided** data, computable at $s=2$ without assuming divisibility across the strip.
Then $T_n b_{<n}=Y_n$ exactly. Its largest singular value is bounded independently of $n$ by disk multiplication; the product of its $n$ singular values is at least $|d_1(0)|^n>0$ by the first triangular block.
Thus at most $O(n/\log n)$ singular values are $\le n^{-1/3}$. The others contribute only $O(n^{2/3})$ to $\|b_{<n}\|^2$ by $\|Y_n\|=O(1)$.
For left singular vectors $u_i$ and positive singular values $\sigma_i$, it remains **exactly** to prove
$$\sum_{\sigma_i\le n^{-1/3}} |\langle Y_n,u_i\rangle|^2/\sigma_i^2=o(n).\tag{IV}$$
Swap $U,V$ for the other doublet. This is a rank reduction, **not** a free bound on tiny singular values. Independent inputs must control the numerators against these denominator-selected modes.

Use the measured subspaces, not an inverse supplied with the answer. Compare tail-certified projections from the two inductions, with the same signed charts at each prime; separate the $G$ and $VH$ near-null spaces by principal angles.
At a candidate zero test normalized evaluation and derivative vectors: the adjoint multiplication law on the disk kernel is multiplication by the conjugated symbol, with a triangular derivative version. Bound the finite-section truncation before invoking this as localization.
The joint null directions are the analytic place to try the twist-row test of §3.1. A zero of one symbol alone is not a joint defect. A twist reduction requires its own conductors, kernels and signed transport; estimates at one fixed point do not control all approaching boundary modes.
The virtual control is $D=G,P=H^2$ with its own bulk. Its pole forces failure of the sublinear test; an off-line quartet gives exponential coefficient limsup by the convergence radius. This needs no degree-four holomorphy.

If verified, $M=L(\sqrt{-u})$ and $\mathcal U$ supply **external orientation** and independent Frobenius labels, not intrinsic cusp positivity. Distinguish an annihilator ideal from its quotient $\mathbb Z[t]/(t^4-3t^2+1)$, and character Gram positivity from an estimate on (IV).
Identify both signed lifts in a common extension, test inertia and the prime 2, and compare a mixed tensor with the candidate self-tensor. `4beb839` §4.2 detects abscissa-one central flips by a mixed meromorphic germ, not arbitrary sparse changes or genuine cancellation.
Correct the R3 sign per `716421e` §6: at $x=-\varphi,y=1-\varphi$, $g_x,-g_y$ have order five, $-g_x,g_y$ order ten. Balanced flips preserve Adams identities and fixed-twist symmetric cube and fifth **divisors**, not the functions or reflection.
Test also thin cubing, a delayed flip passing any prefix, and a nonreflecting Euler patch. A formal representation-ring functional cannot substitute for the analytic numerator estimate. Infinite towers of positive twists would not resolve the untwisted tower; price its own relation ranks and cup products.

### 3.3 Close the real-pole branch before chasing decimals

`a515b6f` §§1.1–1.4: in $z=s-1/2$ write $V_6$ for the odd completed six and $F$ for the odd completed ten. The virtual completion is $\sqrt{41959}\,V_6^2/F$.
Unconditional in that report: a pole below .67, a nonreal pole below .89, and a separate residue $>78/1929$ in modulus below 56. **If** any real pole, **then** a quartet $\pm x\pm iy$ with $x>.08$, $0<y<2$. The quartet is not asserted unconditionally.
Total pole order $\le2$ below .93 would force a simple pair at .135–.142. No such budget is known. Central multiplicity three and separately a .665 gap survive the 39-moment positive **fractional** relaxation with the single upper budget.

1. Branch first on centre multiplicity $1,3,5,\ldots$ using a positive Poisson bound ($V_6$ has a simple zero). For noncentral real alternatives reserve the real pair in addition to the mandatory centre.
2. For every real-pole branch tile the entire escape region, including limiting edges conservatively. Deduct **four unit atoms at the same reflected coordinates** in each tile from every constraint, not four independently chosen extrema as witnesses. $V_6$ is zero-free there.
3. Add translated Poisson equalities $\Re(F'/F)(c+it)$ with $c>1/2$ in shifted coordinates; evaluate gamma, ramified terms and Euler tails outward. Subtract the mandatory atoms before bounding the residual measure. Use both lower and upper budgets.
4. Use extra heights and differences of kernels with separately certified remainder; prove dual inequalities on the continuum by harmonic boundary bounds, with an analytic tail. Refine uncertain tiles, branch on additional integer occupancies and match counts at the enclosed six-zeros.
5. Couple the induced 12s and $Q_s$ via $u+v+h=q_s+2g$ at the same point. Off-axis in the escape box $h=0$, forcing $u+v\ge2g$; centrally $g\ge3,h=1$ and the odd sign $q_s\ge1$ force $u+v\ge6$. Never assume which factor pays.
6. Empty **every** real branch to exclude real poles. If the relaxation survives, publish its atoms, residuals and integer gaps, not a list of zeros. To use the .08–.22 alternative one still needs the wider .06-by-4 exclusion.

`716421e`'s 86 million is a **cutoff**, 4,998,469 good primes; 4,905,942 used at $T=18$. It does not replace the R4 ten-sieve through $e^{21}$.
Keep both doublets, common embedding, square correction $-\nu w(1/2)/2$, expanding band and nonresonant mesh. The abstract 2π/T resonance fails; a signed GRID success targets nonnegative line orders, not Artin alone. DIAGONAL needs orientation.
The completed spin derivative $U_6'(0)$ and finite $L'(1/2,6_s)$ already have reported nonzero enclosures in `8d884ee` §4. Define any different $H_6$ first. Neither is the ten's central order or a derivative of the other degree-ten companion.

## 4. Missing Attack IV — transport a priced defect, not a metaphor

**Proposal:** attach to a marked map its image ideal, the section of the allowed real body above the mark, and the price of lifting that mark through a second map. Demand a commutative comparison with an explicit loss on the *same inputs*.
(I) measures what a power map must pay for contracting an image. (II) prices an integral image against its actual section. In (IV) the squared inverse cost plus one is the ratio of products of nonzero eigenvalues for $T_nT_n^*+Y_nY_n^*$ versus $T_nT_n^*$, by restriction to the image and the determinant lemma.
The last identity requires $Y_n$ in the image. It does not turn a complex norm into an arithmetic index. An image with the same elementary divisors and the mark rotated onto a small singular direction is the universal negative control.
Here is a specific transport that can actually be proved between I and II.

### 4.1 Two thin Frey families buy the missing square-divisor estimates [derived]

For a signed primitive triple let $C_F$ denote its largest absolute term, $N$ the squarefree conductor after the R4 sign normalization. Suppose on the indicated family
$$C_F\ll N^{1+\eta}.\tag{V}$$
Equivalently for strict exponent targets one may allow arbitrarily small extra slack and use primal $\delta_f\gg N^{-1-\eta}$ by §2.1, absorbing the aspect logarithm. This is a **restricted hypothesis**, not available for free.

**Split.** Use $256+(r^{32}-256)=r^{32}$. The three odd factors $c,B-4,B+4$ are pairwise coprime. For an exponent $k$, the $L_8$ charge is $\le k-1$, and $\lfloor k/2\rfloor\le k-1$.
Hence $N\ll r^{33}e^{-\ell}$ and $\ell\le(33-32/(1+\eta))\log r+O(1)$. Any **$\eta<1/31$** gives strict saving in §1.3. No squarefreeness assumption on the quartic factors.

**Prime starts: an explicit degree-64 identity.** For the two signs put
$$F_+=2p^4-1,\quad F_-=p^4-2,\quad A=-F_\pm^4,\qquad B_+=16p^4(1-p^4),\quad B_-=16p^8(p^4-1),$$
using $B=B_\pm$ only in this identity. Then $|A+8B|=G_\pm$ and $A-B=-D^2$ with $D_+=1+4p^4(1-p^4)$, $D_-=p^8+4(p^4-1)$. Direct expansion gives
$$A(A+8B)^3-64B(A-B)^3=(A^2-20AB-8B^2)^2.\tag{VI}$$
The affine parameter behind it is $z=A/B$ with $z(z+8)^3-64(z-1)^3=(z^2-20z-8)^2$. It is the same identity for **both** starts, not a quadratic-field exceptional count.
For odd large $p$, $A$ is odd, $(A,B)=1$ since $F$ is prime to $p(p^4-1)$, and $(A+8B,A-B)\mid9$. A common divisor of the first two terms could only be 3-primary. But $3\mid B$ for every integral $p$, so the triple is already primitive.
The even term is divisible by 16. After choosing signs and ordering, the largest size is $\asymp p^{64}$ by the leading term of the square. This gives two distinct signed semistable tests, not two embeddings of one asserted Frey curve.

**Extra arithmetic structure.** The ratio $A(A+8B)^3/(64B(A-B)^3)$ is $j(E')/1728$ for the auxiliary curve
$$E':\quad y^2+3Axy+A^2(A-B)y=x^3,\qquad c_4=9A^3(A+8B),\quad \Delta=27A^8 B(A-B)^3.$$
These follow by the Weierstrass formulas; the line $y=0$ meets the cubic triply at $(0,0)$, giving a rational three-torsion point. At primes outside $6AB(A-B)$ dividing $G$, the curve has **good** reduction and $v(j)=3v(G)$.
Thus attack the mark also as high contact with the elliptic point $j=0$ along a rational three-isogeny family. A calculation charging only the bad discriminant of $E'$ is blind there. The full-two-torsion Frey curve **of the triple** is a different curve.

Write $C=p^4-1$, $R(n)=n/\operatorname{rad}(n)$ for positive $n$ and $R_*=R(C)R(F)R(G)$. Taking radicals in (VI) gives
$$N\ll p\operatorname{rad}(C F G)\,|D|\,|A^2-20AB-8B^2|\ll p^{65}/R_*,$$
by the degrees $1+4+4+16+8+32$. Shared primes can only improve the upper bound. Thus $\log_p R_*\le65-64/(1+\eta)+o(1)$.

Now **conditional only on the indicated price sheet** `f2965f2` §4.1 (8)–(9), let $A_j$ denote its odd discriminant product, $j=0,1$ for $+,-$. Then
$$A_j\gg p^{296-4j}/R_*^{32}.$$
Indeed the no-loss exponents are $28-4j+31\cdot4+20\cdot4+4\cdot16$. On $C$ the loss $31k-32+\gcd(32,k)$ is $\le32(k-1)$; at 2 the whole $31k$ costs at most $32(k-1)+32$.
On $F$ the retained exponents are $20,8,0$ for odd, twice odd and four-divisible orders. The loss from $20k$ is at most $32(k-1)$, tight at two. On $G$ the loss is $8\lfloor k/2\rfloor$. No simple-kernel replacement is made.
Consequently the **unrestricted** minimum satisfies
$$\frac{\log\lambda_{32}}{32\log p}\le-\frac{77-8j}{64}+\log_p R_*+o(1).$$
So (V) with **$\eta<5/4091$** gives a strictly negative linear margin on both branches; **$\eta<13/4083$** suffices on plus alone. This includes the $3/64$ Minkowski tax. It does not give the same bound on the rational direction.

**Noncircular experimental contract.** A separating integral row of height $\le N^\alpha$ on at most $N^{5/4+o(1)}$ cusp labels of index $\le N^{3/2+o(1)}$ gives $m_f\ll N^{2+\alpha+o(1)}$ by B01 and Deligne. The same holds for one cusp.
Use $\|f\|^2=N^{1+o(1)}$ (`0ff3957` §2.2) and §2.1 to obtain (V) for every $\eta>\alpha$. Thus a **fixed positive** height exponent below the indicated cut suffices; no height-one or universal all-centre theorem is required.
Conversely infinitely many nonnegative normalized minima on branch $j$ would force $N\ll p^{65-(77-8j)/64+o(1)}$ and selector height $\ge N^{(13-8j)/(4083+8j)-o(1)}$ for **every** such support. Fixed-conductor repetitions have bounded $C_F$ by the same period comparison.
The modular route must exploit the displayed factorized family, not infer a conductor bound from its desired square loss. The direct quartic-ideal route in §1 is an independent competitor and supplies adversarial candidate parameters.

### 4.2 Coverage without fictitious edges

The 41-file v22 register at `89f29cc` counts **generators relative to recorded Horn rules**, not independent axioms: 48 free rules, 21 mandatory singletons; 17 printed rules, 27 singletons plus a two-file choice. $K_{qual}=21$, $K_{exact}=28$.
For each proposed transport record a source predicate, quantifier order, base-change degree, exceptional set, target **clause**, metric and intercept. Test the complement closure again only after an audited whole-file edge. The qualified Vojta–cosets edge matters; the proposed all-rank subspace edge is not yet a decrement.
Route the seven blocks explicitly:
- Geometric heights: (I), stable determinant comparison, and separate eventual valuation clauses; do not replace them by one curve's Jacobian.
- Approximation and values: (V)–(VI) for restricted abc; for FourTerm retain noncollision and $N\ge7,N\ne8$. A univariate tail is not binary Landau counting **and** sector packing.
- Analytic functions: (IV) on the two spin constituents first; then require genuine tensor or induction transfer to the projective pair. The spin four is not the Dedekind permutation quotient. Entirety is not ERH.
- Class fields: separate twisted and untwisted generator/relation estimates and discriminant budgets. A density in one finite field is not an all-field estimate.
- Shimura incidence: preserve exceptional loci and orbit complexity under the actual period map. The pure orbit lemma is not mixed height control; retain R4's CM index and parity corrections.
- Galois and torsion: test marked Selmer lines versus embedded extension counts **with** the image hypothesis, not as a proof of uniform image or torsion.
- Additive expansion: compare ratio collisions to genuine sum/product growth only via a proved map to bounded-degree number fields. Cyclic logs modulo $q-1$ and fixed-characteristic obstructions are not the printed number-field inequality.

This is a proposed common operation with two exact arithmetic stress families, not a deduction of all seven blocks from a single definition. Freeze a transport if it forgets the mark, changes fields for free or buys its conclusion as a norm axiom.

## 5. Fold-in rules — separate each audit atom

**Rule zero:** pending means OFF. IF a statement is qualified, THEN use only its explicit restricted variant, rerun the affected inequalities on paper and label descendants conditional. IF refuted, THEN remove the edge, not unrelated evidence. No result changes a ledger automatically.

1. **Fable Combined Construction.** IF the same mark survives on both sides of a specified base-change square and all embeddings meet the budget, THEN distinguish a single example, a uniform subfamily and all odd $r$; only the last retires that price problem. IF only a determinant or average, THEN retain the exact missing cokernel or oscillation as the test.
   - Brox PR 21 `9aa2d71`: IF FP04 and IR14–16 give a noncircular norm, power compatibility and integral lift, THEN insert each separately into §1.2. ELSE use the valid comparison or density estimate only; the earlier update at `627ab77e2` is not an audit of the later pin.
   - rain-1 PR 3 `f9de83e`: IF the recurrence passes, THEN use it on its displayed DVR block; require an additional marked comparison for normalization or Hecke balance. ELSE compute determinantal ideals directly; the raw pole-branch counterexample still tests any replacement.
2. **External Audit A.** IF Brox main `a26553b` survives, THEN import only its own bounds. IF Dexter `8592013` passes, THEN use native non-CM good-$p$ two-ghost prices, with ordinary, supersingular, ramified and even-residue-degree tests. At 7 compare 343 vs 49 at shift three; reoptimization is not tower compatibility. ELSE keep explicit transfers as upper bounds only if verified.
   - IF triple-dependent operators evade fixed-map rigidity, THEN price Taylor order and overlap discrepancies, including $(1,256,257)$; ELSE abandon only that operator class. IF an SMT ablation fails, THEN state the indispensable assumption, not the solver's conclusion as a theorem.
3. **External P2/P3 Closure.** IF pure orbit transport compiles with its consumer and the ramified Euler factors match, THEN promote those two clauses separately; ELSE no whole Zilber–Pink or ERH edge. IF full CM orbit averaging survives $-167$, THEN specify the orientation and weights; ELSE retain it as a signed decoy.
   - Check the other two forks' Milnor–Wood and lattice claims on their own hypotheses, the order-four Skolem composite repair, short-column determinant independence, first-order bad-prime fixtures and exact statement binders. IF any fails, THEN isolate its bad input; no transfer by title.
   - IF signature exclusions pass, THEN record only the conditional Beal range. IF Turchet PR 7 or the separate Selmer comparison passes, THEN record the exact exponent range or large-image degree, respectively. ELSE retain the conditional target, including the dyadic resolvent test.
4. **Astra Lane 4 R3, BIG1-T2.** IF the seven-adic tails, saturation and regulator checks all pass, THEN adopt only the stated eight-point and fixed-$J_{30}$ clauses; otherwise keep any verified local or lattice computation, no global census.
   - IF the additive-cycle and punctured examples pass, THEN compare their costs against (I) **outside** the literal noncompact exclusion. ELSE (I) stands for independent checking. IF the retract proof fails, THEN retain the older obstruction only under its actual hypotheses.
   - IF the positive unit, lift, ramification and orientation pass, THEN use those labels in §3.2. IF norm indices, capitulation, twisted towers or the 30,720-degree field pass separately, THEN add only the corresponding statistics. ELSE use the existing oriented chart, no tower premise.
   - IF the 2534/3360 data, 75/50/25 counts, 300/12/4 tree and tangency bound pass, THEN bind each to its own order and marked map. ELSE use them as attempted decoys only; no effect on the linear-algebra identities.
   - IF the 18-character classification, three-point Gram, ideal calculation or Fricke enclosure passes, THEN attach each independently to the correct finite or analytic gate. ELSE retain Adams and the older signed tests. No finite gate proves (IV).
5. **Opus `df5697d` and `48342cf`.** IF the literal stable-model binding, $3^m/4^{-m}$ sandwich for $m=1,2$, archimedean lower mass, logarithmic error and C29 substitutions pass, THEN B486 becomes a paper implication **from BMY**, at a free intercept only.
   - ELSE keep C22 explicit. Independently test the unmarked genus-two first-differential and moving elliptic Néron arrows, field degree before slack, and the depth-two/three prime exceptions. Failure of one does not kill the other two. Count estimates for an explicit witness are not failures of the optimum.
6. **Carbon Ultra A #2.** IF `e9c75a2` passes, THEN adopt its negative-coordinate maximum, dyadic formula and five selectors separately. ELSE fall back to individual local branches and reverified rows. Do not splice its normalized different onto the rational split start.
   - IF `f2965f2` passes, THEN activate precisely (5), (7), (8)–(9) and the old-mark transfer where applicable. ELSE (VI) and the radical bound remain; withhold the minimum conclusion until the price sheet is repaired. Keep Q4 independently gated.
   - IF `8d884ee` passes, THEN accept its strict range and numerical derivative only as separately checked. ELSE fall back to the qualified strict $9/10$ result of `d2f22a3` with `95bac47`'s exponent correction. `716421e` still needs its own recursion, label-model and grid audit; IF it fails, THEN do not announce $6/7$ even conditionally on energy alone until repaired.
7. **Coach #2.** IF a lemma survives independent attack with original quantifiers, THEN replace the smallest affected obligation. IF a countermodel passes, THEN freeze exactly the class satisfying its hypotheses and name the next escaped hypothesis. ELSE retain the disputed assertion as a test, not an input.

Separately audit `a515b6f` and `af0a62b`. Reserve the fixed-curve duplication and ideal-class program (`62b18b3`) for its permanent seat. New results from there, Lane 2 R6 or sealed BIG collections displace duplicate tasks only after cross-family review. No frontier, coaching or sibling material flows back into BIG1, BIG6 or BIG8.

## 6. Three nonoverlapping commissions for Stage 2 review — not launches

Each must return a mathematical theorem or an explicit scoped obstruction, hypotheses in binder order, proof and replayable certificates for numerical claims, a dependency-ablation table and a falsifiable next inequality. A failed search is neither an impossibility nor a successful kill test.

**BIG9 — fourth-power constrained ideal incidence.** Own only the three fixed quartic norm pencils of §1.3. Primary endpoint: simultaneous moving-square loss for the actual starts, not another marked tangent.
- Produce the finite bad-prime and ideal-class charts, unit balancing, equations of the affine fourth-power slice and a dyadic exponent table from the small-prime boundary to $15/2$. Prove a saving on the full missing interval or a theorem narrowing it with a quantified residual.
- Attack uniform split loss separately from density. Expose any interchange of $r$ and $B$, single-sign vs simultaneous requirements, and the price of removing earlier factors. Stress exact order seven, a cubic hit at 17, both reciprocal starts and unrestricted Pell packets.
- No Q4, external Hodge, tower or ABC premise by default. Failure route: exhibit concentration on a specified exceptional subvariety **and** say whether its points satisfy the fourth-power condition. Do not repeat Combined Construction, BIG2's descent, BIG3's tangent or the permanent fixed-prime analysis.

**BIG10 — normalized flag expansion on the two new Frey pencils.** Own the all-extension minor problem (II)–(III) and the marked conductor thresholds in §4, not selector hunting.
- Derive a uniform normalized basis-sum expansion on the bulk and a separate true section estimate at low rank, or a realized family of violating flags. Target the marked $r/(2D)$ first at exponents strictly below $1/31$ and $5/4091$; a radius-only theorem must be labeled as such.
- Require oldform-index and pivot-multiplicity cancellation in common integral coordinates. Compare 110, 330, 690, the 53130 pair, and a rescaled $Z$ giving the same quotient. Demand an explicit map before using nonlinear lift counts. No squarefree shortcut at 3360.
- No BIG1 tree, rain-1, ternary universality or unverified period comparison as a premise. Keep the conditional price conversion separate. Not BIG4's broad frames, LP or monster selector, BIG7's averaged repulsion, or the permanent sign-core algorithm.

**BIG11 — simultaneous analytic division by separated singular directions.** Own (IV) for the stacked $G,VH$ and $G,UH$ systems with undivided numerator jets. No further generic Euler-factor search.
- Prove a uniform near-null projection estimate using independent numerator information, or classify exactly which near-kernel directions evade the proposed induction or displacement identities. Give a scale-by-scale bound on unresolved rank, smallest singular values and tail amplification.
- Controls: a common boundary zero with and without numerator cancellation, an interior quartet, the virtual $H^2/G$, a delayed balanced patch and an independently oriented mixed test. A small forward residual without inverse-weighted errors is a failure.
- Do not assume E4, unit-field identifications, twist improvements, Fricke for the target or the raw Laguerre identity. No repeat of BIG5's periods, central jets or contour work, BIG7's signed shell, permanent Adams/eight-filter work, Lane 2's BSG tests or Lane 3's integer-orbit continuation.

Reserve (I) and the comparison across the pencils for independent proof scrutiny, not another speculative umbrella commission. Broad clean-room invention and rival theories stay with BIG6 and BIG8; the three frontier commissions receive only audited facts plus explicitly stated open problems. Recheck scope after all seals before dispatch.

## 7. Strict handback

**List B — derived here, pending independent review.** Component orbit cost and model reduction; paired radii, exact integral section ratio and binomial minor comparison; dispersion sufficient test and analytic near-null rank reduction; the two explicit conductor transfers. The final height arrows are conditional as marked. Prior finite and analytic certificates are cited, not rerun.

**List A — open.** Moving square divisors, genuine marked norm, both modular estimates, actual denominator-mode cancellation, improved twist energy, exclusion of real virtual poles and the untwisted tower. No new whole-file deletion, no universal theory established. **Gate C 0/6: ABC, AXD, ERH, ARTIN, DED, GEOM open.**

```yaml
completion_record:
  proved: "Paper deductions (I)–(VI): component cost, integral flags, singular-rank reduction and explicit restricted-conductor implications; no execution."
  open_assumptions: "Uniform conductor and square-loss bounds, signed analytic projection estimates, and price-sheet audits remain outstanding."
  refuted: "The noncompact example is not an archive model; one unmarked radius is not the response price; no forced bounded-rank progression follows from the cited energy data."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — two explicit Frey pencils convert a quantitative modular estimate into simultaneous arithmetic loss bounds."
  audit_needed: "Independently check the component dilatation induction, normalized minors, analytic truncation and degree-64 conductor exponents."
  next_attack: "Bound the marked response quotient on the degree-64 pencil at a fixed exponent strictly below 5/4091."
  deliverables_sha256:
    report: "Literal digest in handback"
    verifier: "Not requested; paper planning only"
    inbox: "Not requested; paper planning only"
```
