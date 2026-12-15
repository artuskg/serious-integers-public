# Row 25 · Projected counting and the simple-type price

**Verdict [unchecked].** (P) follows, with exponent $32g$. For (5) I reduce all possible failures in each dimension to finitely many scalar records under one trusted import. Their sizes remain unknown. A split Tate calculation rules out charging arbitrary monodromy length to every fixed-degree evaluation determinant. Gate C +0/6, +0/41 and Gate D +0/6, +0/41. No Lean closure.

**Pins.** Source snapshot `3fb7819e`. Let L denote [LangSilvermanConjecture.lean](../../statements_only/statements_only/LangSilvermanConjecture.lean#L304-L379), CP numbers denote Wall 3 checkpoints, in particular [CP036](../persistent/astra63_programm_a_wall3/CP-W3-036.md#L8-L104), and D1 denote [the model proof](astra63_w23_duel1_obs_w3_model_prover.md). All new arguments are paper proofs `exec: false` except the explicitly separated finite checks. No audit status transfers to this report.

## 1. LOAD-BEARING PROVED

### 1.1 What has to be counted

L304–342,352–377 quantifies over every ground field $F$ of degree $D$, every $A/F$ of dimension $g$ and every embedding. By D1:12–22,38–46 the absolute quadratic height $q$ comes from an integral ample polarization, generation means density of the ground endomorphism module, and the regulator uses the half-pairing. At $B_*=(2D)^{\operatorname{ack}(32,g)}$ one needs

* the floor $1/B_*$ off torsion and at most $B_*(1+\lfloor\sqrt{B_*T}\rfloor)^r$ points through integer $T\ge0$ in **every** subgroup of rank $\le r$,
* for $g>0$, Below and Over at $B_*q(P)$ for generating singletons, Over at $B_*t$ for generating sublevels and at $(B_*r)^r\operatorname{reg}$ for independent generating lists.

Dimension zero gives just the identity. [CP035:8–20](../persistent/astra63_programm_a_wall3/CP-W3-035.md#L8-L20) and D1 give (O), including **unnormalized** ground bad support and the ground Néron lattice ([reconciliation](../wave-20/ACTIVE_ERRATA.md#L420-L421), `3e1fbe92`, `9c561376`, `f30d1e88`). CP036:45–93 uses (P) on successive actual connected quotients over $k=F(A[15])$, $d=[k:\mathbb Q]\le15^{4g^2}D$. An endomorphism selects a visible first direction, but the charge is on the original lift. A further isogeny can erase torsion. The endpoint is $B_*\ge(2DL)^{2^{28}(g+1)^5}$ with $L$ there the maximum of 1 and the representative ratios $H(B_i)/\max(1,S_i,\delta_i/(16d))$.

[Preaudit:235–247](preaudit_cp_w3_088_151.md#L235-L247) and *blind audit:11–16,26–32,119,135–137* *(private archive)* used the 078–087 boundary. Their family and positive isogeny-field estimates miss general inputs, e.g. that different vanishes for rational descent. CP116 imports 030 and 032, CP100 imports 071. [Reconciliation:412](../wave-20/ACTIVE_ERRATA.md#L412) distinguishes two-family 032 from qualified 030. Nothing below needs 030, 071 or the tower computations.

### 1.2 Projected count

**PROVED-FULL [theorem | unchecked | universal].** For any number field $k$ of degree $d$, semistable polarized $Y/k$ of dimension $1\le h\le g$ and $k$-surjection $p:Y\to B$ onto a positive-dimensional geometrically simple variety with rational $B[3]$, put
\[
 H=H(Y)=1+\max(0,h_{\rm st}(Y)),\quad S=S_k(B)=d^{-1}\sum_{v\ {\rm bad}}\log Nv,\quad
 \delta=\log|\operatorname{disc} M|/[M:\mathbb Q].
\]
Use original stable Faltings height. $M$ is the field of moduli of $B$ with any ground polarization, ordered full level three and $\zeta_3$. The root lies in $k$ by pairing with a polarization divided by its common 3-power in Hom. Define
\[
 y=\min(H,\max(1/(32gd),S,(\delta-12d)/(2d))),\quad H'=H+\log^+(1/y),\quad
 V=2^{100}(g+1)^{36}H'/y,\quad t=H/V^2 .
\]
Then $\#p\{P\in Y(k):q(P)\le t\}\le V^{32g}$, including torsion. Subtract $p(0)$ if necessary to obtain a homomorphism by rigidity. The kernel, projection complexity and target height are unrestricted. This strengthens CP036:26–31. The two regimes are already present in [031:8–77](../persistent/astra63_programm_a_wall3/CP-W3-031.md#L8-L77) and [032:8–96](../persistent/astra63_programm_a_wall3/CP-W3-032.md#L8-L96). I give the common argument with a different local proof at bad places.

**Choice of places.** Use $c_w=\log Nw/[K:\mathbb Q]$ at finite places. Use the archimedean test over $K=k$ if $y=1/(32gd)$. Otherwise if $S\ge y$ use the bad places of $B$ over $K=k$. In the remaining case choose $\tau:k\hookrightarrow\overline{\mathbb Q}$ and places of $K=k\tau(k)$ of total weight $\sum c_w\ge y$, with $B$ good and $\tau$ induced by local inertia, moving the marked class.

Indeed primes $\ell\le d+1$ cost at most $\psi(d+1)+\psi(d)\le12d$ by the different bound $e-1+e v_\ell(e)$ and $\psi(x)\le4x$. Larger bad primes cost at most $dS$. At a remaining prime the $e_v$ local inertia embeddings of $k$ include $e_v(1-1/e_M)$ moving $M$, with absolute indices at the underlying places. Tame composita of the two copies have index $e_v$ by passage to the maximal unramified field. Averaging over prolongations, each matching embedding contributes local degree weight times $\log\ell/e_v$. Summing recovers the remaining marked different $\ge\delta-12d-dS\ge dy$ across $d$ embeddings.

The specified reduction identification of $B$ cannot lift in geometric $\operatorname{Hom}^0$. Apply [028:8–52](../persistent/astra63_programm_a_wall3/CP-W3-028.md#L8-L52) at depth $1>e_v/(\ell-1)$. Its formal division lemma makes a rational lift an isomorphism even with $\ell$ in the denominator. Specialization injectivity on Hom and prime-to-$\ell$ torsion preserves the markings, and inertia fixes $\zeta_3$. This contradicts movement.

**Recover rank on a subgroup.** Use the principal $Z=Y^4\times(Y^\vee)^4$ of D1:121–127, restricting to the given polarization on the first axis. Take $X=Z$ over $k$ except in the moving case, where $X=Z\times Z^\tau$ over $K$ with paired lifts $(P,P^\tau)$. Write $\Lambda$ for the principal class and set
\[
 m=\dim X\le16g,\qquad n=4\lceil 2^{64}(m+1)^{20}(H'/y)^2\rceil,\qquad b=m!n^m .
\]
Since $32m^2n\le2^{72}(m+1)^{22}(H'/y)^2\le V^2$, failure gives more than $(32m)^m b$ lifts with distinct images.

Maintain more than $(32m)^a b_C$ original lifts in a coset of a $K$-subvariety $C$ of abelian group type, $a=\dim C$, $b_C=\deg_{n\Lambda}C\le b$, initially $C=X$. Write $L_C=\Lambda|_C$, $\chi=h^0(L_C)$, $N=n^a\chi=b_C/a!$. The even bundle $nL_C$ is defined over $K$ by pulling the Poincaré bundle back along the polarization graph and taking power $n/2$.

Translate into $C$ by one member. In the archimedean case fix one embedding and choose a shortest symplectic dual period $v$ for $L_C$. Its squared length $\rho^2\le 2a\chi^{-1/a}$ by Minkowski on a cube of dual covolume $1/\chi$. Keep a largest of $32m$ equal bins of $\theta(x)=\Im\mathcal H(x,v)\bmod1$ for the polarization Hermitian form. Subtract a retained member to get $0\in U\subset C(K)$. In the other cases just subtract a member. Then $|U|>(32m)^{a-1}b_C$. Rows in $mU$ have height $\le8m^2t$ by the norm triangle inequality, phase distance $\le1/32$ when required, and remain paired in the moving case.

If the complete system on $C$ lacks full evaluation rank there, take a divisor $D_0$ containing $mU$. The reduced intersections $\bigcap_{x\in jU}(D_0-x)$ for $j=0,\ldots,a$ are nested, contain zero and have component degree sum $\le b_C$ since every cut retains a component or cuts it with its own degree. Two consecutive dimensions agree. A top component $T$ of the later intersection translates by $U$ onto top components of the earlier $W$. Thus $\bigcap_{z\in T}(W-z)$ contains $U$ and is a union of stabilizer cosets.

Intersect with all $K$-conjugates. The result still contains $U$, is cut by finitely many numerically equivalent translates or conjugates by Noetherianity, and is a union of cosets of the identity component $C'$ of the common stabilizer intersection. It has at most $b_C/b_{C'}$ such cosets. Undo translation on a largest part and restart on $C'$ of strictly smaller dimension. Zero cannot retain two lifts. Thus we obtain $N$ independent rows on one $C$. Distinct images force $C\to B$ onto by simplicity. Semistability passes to $C$ by unipotence.

**One determinant.** Let $J$ be the total finite evaluation cokernel length on these rows over a Moret–Bailly (MB) extension $K'$, weighted by log residue norms and divided by $N[K':\mathbb Q]$. Put $G=0$ except in the archimedean test, where $G=n/(1024\rho^2d)$. Then
\[
 0\le J\le8m^2nt+2^{20}(m+1)^4H'-G
             < n y^2/(2^{40}(m+1)^3H')-G. \tag{A}
\]
Here are the normalizations. By D1:156–183 and [Pazuki Thm 3.4](https://arxiv.org/pdf/0907.1458v2#page=12), subtract the source slope $-h_D(C)/2+\tfrac14\log(N/(2\pi)^a)$ from $n$ times the mean $L_C$-height, and add the mean archimedean log determinant per row. $h_D=h_{\rm st}+(a/2)\log\pi$. Addition with the complement has degree $\chi^2$, so $h_{\rm st}(C)^+\le16H+2m+\log b$ by isogeny comparison, duality and the complement lower bound $-2m$.

For shortest ordinary period length $\eta$, a probability-Haar unit section has supremum at most $S_\sigma=e^{\pi/2}\sqrt{\chi/\nu_{2a}}\,n^{a/2}\max(1,3/\eta)^a$ by the ball mean inequality, $\nu_{2a}\ge(2/\sqrt{2a})^{2a}$. By [Gaudron–Rémond Prop. 3.6](https://arxiv.org/pdf/1105.1230v1#page=10), $\operatorname{avg}\eta^{-2}\le11\max(1,h_D,\log\deg_{L_C}C)$. Thus Hadamard with $\sqrt N S_\sigma$ per column, allowing also a factor $2+2\rho/\sqrt n$ where used, and the slope cost at most $512(m+1)^2(H+m+\log b)$. Use $\log b\le256(m+1)^2H'$ and substitute $n,V$ for (A).

For $G$, [031:31–52](../persistent/astra63_programm_a_wall3/CP-W3-031.md#L31-L52) applies at every extension of the chosen embedding. If $q_0v$ is the first ordinary period, translation by $v/n$ has order $nq_0$ by primitivity. The theta commutator gives equal eigenmultiplicities. In the unitary Appell–Humbert frame the Fourier integral along $v$, shifted by imaginary $s$, bounds frequency $l/q_0$ by
$S_\sigma\exp(\pi n(\rho^2s^2+2s(\theta(x)+l/(nq_0))))$
using a real lift of the phase. Minimize in $s$. Frequencies in one eigencolumn have $l$ fixed modulo $nq_0$. In at least half the columns the residue fraction lies in $[1/4,3/4]$, giving distance $\ge3/16$. Reserve half the Gaussian exponent and sum the remainder at unit spacing to get the allowed factor above. Hadamard saves at least $n/(1024\rho^2)$ per row there. Hence $G\ge ny/1024$, impossible in (A).

**Good $C$ at a moving place.** In $Z$ sum the first projection of $C$, the inverse-inertia transport of its second projection and all their local $k_v$-conjugates. This finite sum $D_v$ descends, is potentially good as an image of good varieties after extension, and good by semistability. Both projections now land in good targets $D_v,D_v^\sigma$ for the chosen inertia element $\sigma$. Paired rows have identical reduction in their identified fibres. The special difference has rank $r>0$. Otherwise composing with the map to $B$ and then using a rational right inverse to $C\to B$ gives the forbidden rational lift to $B^\tau$.

The reduced kernel has degree at most $2^r\deg_{L_C} C$ by the projection formula since the difference pulls back the common polarization to at most $2L_C$ by the parallelogram. Its smooth translates have together at most $N(2m/n)^r$ sections at level $n$ by Riemann–Roch. Its conormal in the good model is filtered by $r+1$ trivial lines from the subgroup normal and uniformizer. Modulo $\pi^j$, $j=\lfloor n/(16m)\rfloor$, evaluation factors through its $j$-th thickening, hence has image length at most
$\binom{j+r}{r+1}N(2m/n)^r\le jN/2$
by the symmetric powers ($j\ge r$). This costs $\ge nN/(64m)$ before auxiliary extension. The good Poincaré model commutes with base change on sections by higher vanishing, and rigidified extensions agree by vertical divisors on the good model (D1:154–156). Thus order scales by ramification. Good weight $\ge y/2$ contradicts (A).

### 1.3 Bad places, including residue characteristic dividing the level

**Local lemma [theorem | unchecked | class].** Use discrete units of $K_w$ throughout, after unramified splitting. In Raynaud uniformization let $U_0$ be the torus character lattice, $V_0$ the periods, $b_0:V_0\to U_0^\vee$ monodromy, $\varphi:V_0\to U_0$ the polarization and $Q=\varphi b_0^{-1}>0$. Rows lift with integral tropical coordinates $z_i$ and $|\det b_0|=|\Phi_w|$ for the geometric component group ([de Jong–Shokrieh](https://arxiv.org/pdf/1810.02637v3#page=16), hereafter dJS, §§6–7). For any $\alpha\in U_0$ with $Q^{-1}\alpha\notin nU_0^\vee$, write $\lambda=\alpha^t Q^{-1}\alpha$. Then the contribution above $w$ to $J$ is at least $c_w n/(27\lambda)$.

**Two metric details.** An integral MB column has canonical norm $\le1$ at **all** local geometric points. Indeed take a basis localized at the chosen prime before completion. Append any global algebraic point to the rows on a new MB model. Over a common extension the source lattices coincide by Pazuki 3.4(i),(iii),(iv), forgetting the additional marking for comparison and using rigidified identifications. The extending point computes the canonical norm by cubical extension (dJS Prop. 10.2). Global algebraic points are locally dense by smooth étale coordinates and density of algebraic numbers. Continuity gives the assertion. The same comparison computes the row lattices.

In the Raynaud frame the canonical negative log norm equals the good-part frame value plus $nQ(z,z)/2$. Here is the extension of the calculation of dJS Prop. 9.1 beyond principal classes. By [Foster–Rabinoff–Shokrieh–Soto](https://arxiv.org/pdf/1705.08212v2#page=9) Thm 3.10 and Prop. 3.19 take a triple for a symmetric representative of $L_C$, tensor with its inversion pullback and raise to $n/2$. The good-part bundle is symmetric and carries its rigidified model metric. The cocycle relation at $y_0,-y_0$ makes the new constant $c_n(y_0)=t_{\rm biext}(y_0,\varphi y_0)^{n/2}$ under rigidified identifications. Thus its order is $nQ(b_0y_0,b_0y_0)/2$. The linear automorphy term has order $nQ(b_0y_0,z)$ by dJS (6.7)–(6.9),(7.2),(8.2)–(8.3), so the corrected norm descends. The good-part rigidified doubling isometry descends too, since $c_n(2y_0)=c_n(y_0)^4$ and $e_{2n\varphi y_0}(2x)=e_{n\varphi y_0}(x)^4$ by bilinearity. The quadratic correction scales by four, so uniqueness by doubling on the compact quotient proves the formula.

**A single cocharacter.** Choose $q_1\ge1$ with $v=q_1Q^{-1}\alpha$ integral. On the orbit of each lift $x_i$ under $v(T)$ the good-part frame is constant. Expand an integral column there as $\sum_l a_l T^l$. At every rational $s=\operatorname{ord} T$ the Gauss norm gives
\[
 \operatorname{ord}a_l+ls+\tfrac n2 Q(z_i+sv,z_i+sv)\ge0 .
\]
Indeed the convergent Laurent supremum on the circle is the maximum term by reduction over an infinite residue field. Minimizing yields
\[
 \operatorname{ord}a_l+\tfrac n2 Q(z_i,z_i)
 \ge\frac{(l+nq_1\alpha(z_i))^2}{2n q_1^2\lambda}
 \ge\frac n{2\lambda}\operatorname{dist}(l/(nq_1),\mathbb Z)^2. \tag{B}
\]

Translation by $v(\mu_{nq_1})$ acts in this frame, commuting with period descent since $\langle n\varphi y_0,v\rangle=nq_1\alpha(b_0 y_0)$. Its cyclic image has order $h_0>1$ by hypothesis, since the period lattice has no torsion and $v\notin nq_1 U_0^\vee$. The kernel acts trivially. In characteristic zero the perfect commutator pairing of the ample theta group (Mumford, *On the equations defining abelian varieties I*, §1) makes every character occur $N/h_0$ times by conjugation. The character part of a column at $T=1$ is exactly the subseries in one residue class modulo $nq_1$ by Fourier orthogonality. Apply (B) to the original column termwise. There is **no integral projector assumption** or loss at primes dividing $nq_1$.

Expand the determinant multilinearly. Each nonzero term uses exactly $N/h_0$ columns per character by the dimension bound. The mean squared distance on the cyclic fractions is $(h_0^2-1)/(12h_0^2)$ for odd order and $(h_0^2+2)/(12h_0^2)$ for even, at least $2/27$. This proves the local lemma at each prolongation, with original valuation units, so summing uses $\sum ef=[K':K]$.

**Finish.** For $C$ bad at $w$ of toric rank $r$ take a shortest $\alpha\ne0$. Minkowski gives $\lambda_w\le r|\Phi_w|^{1/r}$ since $\det Q^{-1}=|\Phi_w|/|\det\varphi|$. If $\lambda_w<n$ the lemma applies by pairing with $\alpha$. On the principal eightfold construction of $C$ the toric rank is $8r$ and the period Gram determinant $|\Phi_w|^8$ by transposed dual monodromy and principality. A ball of radius $|\Phi_w|^{1/(2r)}/4$ occupies at most half the covolume by its enclosing cube. Hence tropical moment is at least $|\Phi_w|^{1/r}/32$. By dJS Thms A,B,(1.7) and D1:125–127,
\[
 \sum_{w\ {\rm bad}}c_w\lambda_w
 \le512m(h_{\rm st}(C)^++m)\le 2^{20}(m+1)^3H'.
\]
Bad weight is $\ge y/2$ in the remaining moving case, and $\ge y$ in the support case since $C$ surjects onto $B$. Discarding $\lambda_w\ge n$ costs $\le y/4$. Cauchy on the rest gives $J\ge n y^2/(2^{29}(m+1)^3H')$, contradicting (A). This proves (P).

### 1.4 A finite exceptional set for the actual price

**PROVED-FULL [implication | unchecked | universal].** Assume [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality], abbreviated *UV:262–299* *(pinned Tier-1 external import)*. For each fixed $g$, among all actual representatives $B$ of CP036:8–16 with $\beta=\dim B\le g$, put $f=[M:\mathbb Q]$ and $s=S_M(B\text{ away from }3)$. Outside finitely many records $(M,s,H(B))$ one has
\[
                 H(B)\le 2\beta\big(s+\sqrt f(1+\delta)\big). \tag{C}
\]
This holds even including CM. In particular only finitely many actual **numerical tuples** $(D,d,M,S_k(B),H(B))$ per $g$ can fail (5) with $C_g=g$. No finiteness of the ambient varieties, embeddings or polarizations is asserted.

**Descent.** A polarized automorphism fixing the level is trivial by finiteness and torsion-freeness of the level-three congruence kernel. Unique marked isomorphisms give the descent cocycle to $M\subseteq k$, effective by polarized descent (use the ample doubled Poincaré line). Off 3 full level gives semistability, so bad reduction persists and $s\le(d/f)S_k$ by summing residue degrees. The principal eightfold $Z(B)$ of dimension $a=8\beta$ over $M$ has full symplectic level three there by duality. Good reduction of $B$ suffices for good reduction of $Z(B)$.

**Two uses of the same import.** Adapting *the moduli argument, §§1.50,1.56–57* *(private archive)*, I claim for the absolute Satake Hodge height of this marked principal variety
\[
 8 h_{\rm st}(B)\le h_\lambda+O_g(1),\qquad
 h_\lambda\le
 \begin{cases}
 a s+O_g(f^{1/4}(1+\delta))&\text{always},\\
 a(s+\delta)+O_{g,R}(1)& f\le R .
 \end{cases} \tag{D}
\]
The second row will force **bounded height**, beyond a bound on degree.

Here are details to fix the hypotheses. On the fine Siegel three-level space use a smooth projective toroidal compactification and the extended Hodge determinant $\lambda$ pulled back rationally from the ample Satake line (Faltings–Chai, *Degeneration of Abelian Varieties*, IV–V). [Pazuki Thm 1.1 and §2.3](https://arxiv.org/pdf/0907.1458v2#page=2) give $h_{\rm st}(Z)\le2h_\Theta+O_a(1)$ since the reduced imaginary determinant is bounded below by Siegel reduction. The level-four theta nulls have weight $1/2$ on a fixed finer cover. A common power removes multipliers and extends at cusps by theta expansion. They have no common interior zero by the theta embedding. Their projective height is bounded above by the line height plus a constant by bounding section norms on the compactification, integral off finitely many primes. Thus $2h_\Theta\le h_\lambda+O_a(1)$. This comparison of absolute heights adds no level to $M$.

For each positive-dimensional irreducible interior subvariety resolve its closure to smooth projective $X$ with reduced inverse boundary $D_X$ simple normal crossings. Include no divisors over the interior in $D_X$. Pullback $\lambda$ is big by generic finiteness onto the Satake image. We use $K_X+D_X-(2/a)\lambda$ pseudoeffective. To see this, on the immersion locus use the induced metric $G$ from $i\partial\bar\partial(-\log\det\Im\tau)$. Expansion of $-\log\det(I-ZZ^*)$ through degree four gives nonpositive bisectional curvature (negative sums of trace products of positive matrices), sectional curvature $-2\operatorname{tr}((VV^*)^2)/(\operatorname{tr}VV^*)^2\le-2/a$. Gauss and summation starting in the tested direction give $-\operatorname{Ric}\ge(2/a)\omega_G$.

Thus $\log(\det G\,|z|^2)+(2/a)\log\|e\|_\lambda^2$ is a plurisubharmonic weight for this rational class, with local boundary equation $z$ and Hodge frame $e$. It is bounded above across interior rank drops. Generically along each boundary divisor Schwarz on the transverse punctured disk and ordinary tangential disks bounds $\det G\,|z|^2$ by $O(|\log|z||^{-2})$ by Hadamard. The toroidal period expression $N_0\log z/(2\pi i)+O(1)$ in adapted cusp coordinates gives $\|e\|^2=O((1+|\log|z||)^a)$ uniformly on smaller disks. Extend the bounded-above weights there and then across codimension at least two by plurisubharmonic extension. The positive current proves the assertion.

Consequently $K_X+D_X-3\lambda/(2a)$ is big. A nonzero section of a multiple gives $3h_\lambda/(2a)\le h_{K_X+D_X}+O(1)$ off its divisor. In UV take a big integral multiple $l\lambda$ with $\eta=1/(2al)$, leaving $h_\lambda/a$ on the left. Bigness in UV follows from the Hilbert polynomial on the image. Use conventional Weil heights, realized by differences of very ample lines with their closure models on a common graph and continuous conjugation-invariant norms, as in UV:180–249.

On the birational isomorphism open work over a fixed field $k_0$ defining the geometry. Take a projective counting model with maps spread out after excluding finitely many primes. At good primes away from these and 3 the principal polarization and level extend by the abelian scheme extension property and finite étaleness. Separatedness forces the lifted image to reduce in the interior, disjoint from the closure of $D_X$ even at exceptional points. Thus UV:151–178 counts $\le s+O(1)$ over $E=Mk_0$, since normalized support cannot increase under extension.

* Use base $E$ itself, relative degree bound 1 and $u=1/4$. Charge vanishes and the cost is $O_{k_0}(f^{1/4}(1+\delta))$.
* For $f\le R$ use base $\mathbb Q$, relative degree bound $\lceil R[k_0:\mathbb Q]\rceil$ and the same $u$. Charge is $\le\delta_E\le\delta+\delta_{k_0}$ and the base cost is 1.

For the last inequality a local integral generator of $k_0$ has monic minimal polynomial whose factor over the completion of $M$ has derivative dividing the original derivative at the root. The relative different divides the factor derivative. Sum by transitivity, including wild primes. In both applications UV cuts a fixed proper closed set. Repeat on each component of the excluded interior, including the omitted birational and section loci. Dimension decreases, and zero-dimensional strata have bounded heights. This proves (D).

For failure of (C), the first row forces $f$ bounded since $f^{1/4}=o(\sqrt f)$. With that bound the second forces $s,\delta,H(B)$ bounded. Hermite–Minkowski leaves finitely many $M$, hence finitely many possible supports of bounded weight. Northcott on Satake using (D) leaves finitely many principal $Z(B)$, thus finitely many $H(B)$ by duality. Outside these records (C) gives $H(B)\le 2gd(1+S_k+\delta)$. On an exceptional record failure at $g(2d)^{1000}(1+S_k+\delta)$ bounds $d$ and $S_k$, hence $D$ and the possible sums of log prime powers divided by $d$. This proves the finiteness assertion.

### 1.5 What even dimension one costs

**PROVED-FULL [implication | unchecked | class].** For a field $E$ of degree $e$ write $R_E(u)$ for normalized support of places with $v(u)\ne0$ or $v(1-u)\ne0$, $u\ne0,1$. Consider the weak field abc estimate
\[
             h(u)\le A(2e)^{1000}(1+R_E(u)+\delta_E),\qquad A\ge1. \tag{E}
\]
For elliptic representatives (E) suffices with $C_g=4A$, using only their actual $M$. Conversely (5) with one uniform multiplier $C\ge1$ on all non-CM elliptic inputs forces (E) with $A=128\cdot15^{4000}C$ whenever the Legendre invariant of $u$ is non-CM.

**Sufficiency without enlargement.** Put the curve over $M$ in flex form $y^2+a_1xy+a_3y=x^3$ at one nonzero level point (move it to zero and its tangent to $y=0$). Exclude $j=0$ which has bounded height. At an independent level point of abscissa $x$, $3x^3+a_1^2x^2+3a_1a_3x+3a_3^2=0$ by the division polynomial. Put $z=-a_1x/a_3-2$. Then $a_1^3/a_3=3(z+2)^3/(z^2+z+1)$ and
\[
 j=27z^3(z^3+8)^3/(z^3-1)^3,\qquad u=(z-1)/(\zeta_3-1).
\]
Away from 3 every hit of $0,1,\infty$ for $u$ is a pole of $j$, hence $R_M(u)\le s+\log3$. By [CP-W1-115:52–72](../persistent/astra63_wall1_common_theory/CP-W1-115.md#L52-L72), $h(j)/24-6\le h_{\rm st}\le h(j)/12+5$. The homogeneous numerator and denominator give $h(j)\le12h(z)+\log(27\cdot9^3)$ and $h(z)\le h(u)+\log4$. Thus $H(B)\le9+h(u)$. Use $1+R_M(u)+\delta\le3(d/f)(1+S_k+\delta)$ to conclude.

**Necessity.** Over $E$ use $y^2=x(x-1)(x-u)$ and $k=E(B[15])$. Then $d\le15^4e$, $S_k\le R_E+\log2$ and $\delta\le\delta_k\le\delta_E+R_E+\log30+4\log15$. Indeed the extension is Galois, unramified off the indicated support and $2,3,5$. The wild excess from relative indices costs $\le\log[k:E]$ since they divide $[k:E]$, by the Eisenstein derivative bound.

For $j=256(1-u+u^2)^3/(u^2(1-u)^2)$ one has $h(j)\ge6h(u)-20\log2$. Normalize $(X,Z)$ to local max one. At finite places either $XZ(X-Z)$ or $X^2-XZ+Z^2$ is a unit. At infinity if any of $X,Z,X-Z$ has modulus $<1/4$ the quadratic has modulus $\ge1/2$, otherwise the squared product has modulus $\ge4^{-6}$. Hence $h(u)\le4H(B)+28$. Substitution using $1+\log2+\log30+4\log15<16$ gives the stated $A$.

### 1.6 Concrete controls

**EXACT-COMPUTED [theorem | unchecked | finite_test], `exec: true`.** Ran this block with `python3 -B -`. It checks the elliptic data, cyclic means, minima of individual term orders and finite field counts only.

```python
from fractions import Fraction as F
from math import gcd
a,b,x,y=1,10,1,3
assert y*y+x*y==x**3+a*x*x+b*x
C,D=(1+4*a)**2-48*b,b*b*((1+4*a)**2-64*b)
s=F(3*x*x+2*a*x+b-y,2*y+x)
print(C,D,F(C**3,D),s*s+s-a-2*x,D%7)
for l in (1,2,4):
    print(l,sum(F(min(j,4-j),4)**2 for j in [(l*i)%4 for i in range(4)])/4)
print([[min(F(4*(j-i+4*k)**2,8) for k in (-1,0,1)) for j in range(4)] for i in range(4)])
for p in (3,5):
    disc=5**5+4**4*(-7)**5
    assert disc%p and pow(2,(p-1)//2,p)==p-1
    def mul(t,u):
        x,y=t
        X,Y=u
        return ((x*X+2*y*Y)%p,(x*Y+y*X)%p)
    def counts(e):
        el=[(x,y) for x in range(p) for y in range(p**(e-1))]
        sq={mul(t,t) for t in el}
        vals=[]
        for x,y in el:
            t=(x,y)
            h=mul(t,t)
            X,Y=mul(t,mul(h,h))
            vals.append(((X-7*x+1)%p,(Y-7*y)%p))
        r=vals.count((0,0))
        return (r,1+2*sum(z in sq for z in vals)-r)
    (r,n),(s,m)=map(counts,(1,2))
    print(p,r,s,n,m,(n*n+m)//2-p)
```

* $g=1$. On $E:y^2+xy=x^3+x^2+10x$ the outputs are $c_4=-455,\Delta=-61500,j=753571/492,x(2P)=81/49,\Delta\bmod7=2$ for $P=(1,3)$. Nonintegral $j$ excludes CM. $2P$ is nonzero in the torsion-free formal disk at 7 by 028:15–21. Thus $P$ generates. $(0,0)$ is order two and cannot generate, but (P) counts it under the identity. The separate control $y^2=x^3-x$ has CM by $i$. For level four and lengths $1,2,4$ the cyclic means are $3/32,1/8,0$ respectively. The last minimum-order matrix is circulant with first row $(0,1/2,2,1/2)$.
* $g=2$. For $C:y^2=x^5-7x+1$ the outputs $(p,r_p,r_{p^2},\#C_p,\#C_{p^2},\#J_p)$ are $(3,0,0,7,15,29)$ and $(5,1,1,6,26,26)$, using $\sqrt2$ and the symmetric square (replace the canonical pencil by one point). No root through degree two at 3 implies irreducibility of the quintic. Modulo 2 the factors $x^2+x+1,x^3+x^2+1$ give a transposition by cubing Frobenius. Transitivity in prime degree gives primitivity, so conjugate transpositions generate $S_5$ by connectedness. [Zarhin Thm 2.1](https://arxiv.org/pdf/math/9909052#page=2) gives geometric endomorphism ring $\mathbb Z$ for $J=\operatorname{Jac}(C)$, hence simplicity and no CM. Prime-to-residue torsion injection at both primes kills all rational torsion. $[(0,1)-\infty]$ is nonzero by absence of a degree-one function, hence generates. Both examples admit $3\Theta$ embeddings and become admissible identity projections for (P) over their 15-division fields.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**OPEN [unchecked].** CP036:97–104 requires only the chosen actual representatives to satisfy
$H(B_i)\le C_g(2d)^{1000}(1+S_k(B_i)+\delta_i)$ with $C_g\le(2D)^{\operatorname{ack}(4,g+2)}$.
This is sufficient for the printed integer, with no claim of necessity for Row 25. The new finiteness conclusion uses UV as a trusted statement, without a kernel replay. The constants and cuts in (D) give no computable list here. No all-degree numerical bound follows from their existence.

**GAP | cheapest falsifier | escape.** For fixed $g$ retain only actual tuples failing the multiplier $g$ test. For a uniform constant independent of $D$, compare the maximum of their ratios $H(B)/((2d)^{1000}(1+S_k+\delta))$ with $2^{\operatorname{ack}(4,g+2)}$ (empty maximum zero). For the pointwise cap use $(2D)^{\operatorname{ack}(4,g+2)}$ on each tuple. This is the remaining scalar test for the corresponding universal representative claim. Start with a simple non-CM elliptic curve and its true marked field, where a single above-cap ratio would kill that price. For a positive result one can bound the exceptional values directly, or prove (E) at one quarter of the cap on the marked parameters in dimension one and a numerical Hodge-height bound on the exceptional strata in higher dimensions. Independent review of (B), (D) and the two field transfers remains necessary.

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**Restriction [counterexample | unchecked | instance].** The [e5r3 hunch:121](fable52_w23_track2_dreaming_e5r3.md#L121) correctly identifies the direction of bare rank monotonicity. Take any elliptic square $E^2$ with a nontorsion $P$ (e.g. §1.6), the product principal class at level four, and $(iP,iP)$ for $1\le i\le16$. First images are distinct, yet the 16 ambient columns have rank at most 8 because the line restricts to degree 8 on the diagonal. This invalidates direct full-rank inference. Section 1.2 restarts with the complete system on a bounded-degree subgroup. No lower bound on the rank of the restricted ambient system is needed.

**Sharp local barrier [counterexample | unchecked | class].** Fix even $n$. At split multiplicative reduction with parameter $q_T$ of length $l$ divisible by $n$, use the degree-$n$ origin line. For $0\le j<n$ take
\[
 F_j(u)=\sum_{k\equiv j\bmod n} q_T^{k^2/(2n)}u^k .
\]
Choose a common $2n$-th root. These are sections by the Tate theta functional equation since $F_j(u)=q_T^{n/2}u^n F_j(q_Tu)$ in the symmetric frame (multiply the usual origin theta power by $u^{-n/2}$). At coordinate $z$ every term has corrected order $(lk+nz)^2/(2nl)\ge0$. Thus the columns are integral in a cubical MB lattice after extension. Indeed a vertical pole would be seen by an unramified section through a general smooth point on that component, contradicting the canonical bound by dJS 10.2. There are no horizontal poles, so normality suffices.

Choose local rows $u_i=\pi^{-li/n}$, $0\le i<n$. They extend after splitting because each lies on the component of the $n$-torsion point $q_T^{-i/n}$. The MB open subgroup contains these points by the finite flat theta kernel condition (Pazuki Def. 3.1, dJS §10). Only $k=i$ gives order zero, in column $i$. Hence the determinant is a unit, even for $p\mid n$. These are full-rank integral-retraction rows, and unit multiples avoiding torsion work equally well. The lengths occur on actual non-CM curves $y^2+xy=x^3+2^{l/2}x$ at 2 for positive even $l$, since $c_4$ is odd, $\operatorname{ord}_2\Delta=l$ and the node has distinct rational tangents. At $l=n=4$ this is exactly the minimum-order control above.

This kills a strictly positive length-only saving for **every** local row set at fixed degree, even for arbitrarily large $l$. The rows are local. No global small-lift assertion or counterexample to (5) follows. The escape in (P) spends height to discard large $\lambda_w$. A saving proportional to all such lengths would need new global control of the rows or the moduli point.

Proposed coordinator errata row

| `local-replay` · e5r3:121, CP036:26–31,97–104 | Inferring full ambient rank from distinct images, or a positive determinant charge from every large component length | **QUALIFIED [unchecked]** · diagonal rank at most 8 of 16, split Tate unit determinant when level divides length. Subgroup descent and Laurent estimates give (P) on paper. UV leaves finitely many unpriced records per dimension. | Audit §§1.2–1.5. No gate change. | `attacks/wave-23/astra63_w23_w3_projected_counting_p_and_price5.md` |

## 5. DO-NOT-REDO & KILL CRITERIA

If the lattice comparison or cyclic multiplicity fails, reopen (B). If an interior good specialization hits the reduced inverse boundary outside the fixed exceptions, reopen (D). A larger auxiliary discriminant or an unspecified finite maximum cannot pay the printed cap. Keep the actual connected quotient and the original embedding height.

```yaml
completion_record:
  proved: "[theorem | unchecked | universal] (P) with exponent 32g. [implication | unchecked | universal] UV gives finitely many possible numerical failures per dimension at multiplier g. Explicit elliptic weak abc transfers."
  open_assumptions: "[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality] for (C) and (D). The numerical exceptional price (5) remains open. No Lean verification."
  hunches: "none"
  refuted: "Distinct images need not retain ambient rank. Arbitrarily long split Tate periods admit unit evaluation determinants at fixed even level."
  do_not_redo: "Do not infer a height upper bound from rank monotonicity or treat ineffective finiteness as a numerical bound."
  research_leverage: "HIGH — a proposed discharge of projected counting and a finite exceptional set for the remaining price in each dimension."
  audit_needed: "Check MB lattice independence, cyclic Laurent projection, ramification scaling, the Hodge curvature and both UV bases."
  next_attack: "Bound the maximum normalized height on the exceptional marked records within the explicit cap."
  gate_c_delta: "+0/6, +0/41"
  gate_d_delta: "+0/6, +0/41"
```
