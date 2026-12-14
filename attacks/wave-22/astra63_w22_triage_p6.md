# W22-P6 · Can tensor prices certify arithmetic expansion?

**SURVIVES-FOR-CROSS-FAMILY-AUDIT.** The output-rank theorem and the sharp marked bounds survive. The strict count in the trimming example needs correction. The general trimming conjecture remains open. The most useful review addition proves it for a class of multiplicative boxes at the printed cutoff, including arbitrary nonempty subsets of the two-prime grid in R6e.

**Scope.** P6 denotes the submission, R6 the review. Web 6 Pro and Astra constitute **one lineage**. All results are unchecked. Gate C and Gate D each gain **0/6 anchors, 0/41 files**. No kernel run. Paper results have `exec: false` even when tested. Only the designated finite replay has `exec: true`.

**Custody.** The session ledger records 86m 42s. The 49,767-byte reply matches SHA-256 `e82a92cfe9af976a90cc0da07a9067d67971e2730e91dbca5c38615d662cc9cf`. The P6 prompt matches `b416cce540b5eff55b7229e9391ac937f9460e2d7d0fe11b796e86ee5833c6b0`. P6 line references count LF-delimited lines from 1.

All four prompt Lean blocks match the read-only files at `41836df9` byte for byte. The three targets also match the original tar (`fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). The fourth matches the frozen manifest and Lean 4.34.1 interface. Live checks included `ACTIVE_ERRATA.md` lines 104, 113, 165, 176, 202, 210, the strength ledger and `CLM-B4-032`. Finite-field constants, valuation-vector collisions and the distinction between multiplicative and additive spectral axioms remain live guards.

**Row 19 notation.** In `ErdosSzemeredi.lean` 17–21,43–61, $t=n+1\ge1$, $X=N^{1/t}$, $[F:\mathbb Q]\le d$, $N\ge T_9(10^9t^2+d)$, $T_0(z)=z,\ T_{i+1}(z)=2^{T_i(z)}$. Nonempty $A,B,C$ have sizes $a,b,c\le N$, with $0\notin A,C$. Write $S=A+B$, $P=AC$. The target is $|S|>ab/X$ **or** $|P|>ac/X$. Small examples test formulas separately from this cutoff.

## 1. LOAD-BEARING PROVED

### R6a · A geometric progression test for P6's trimming conjecture

**PROVED-FULL [theorem | unchecked | class] · exec: false.** Assume $|S|\le ab/X$. Fix any $q\in F^\times$ of positive order at some finite place. Set
\[
 h=2t,\quad K=h^{2h},\quad M=1+(K+1)\lceil\log_2N\rceil,\quad L=h^2M^2 .
\]
Let $H$ consist of the elements of $A$ whose coset of $q^{\mathbb Z}$ contains at least $L$ members of $A$. Then
\[
 |H|\le 2^{1/h}h\,aN^{-1/(2h)}<a/4,\qquad
 |AC|\ge (a-|H|)\max_\lambda |C\cap\lambda q^{\mathbb Z}|/L. \tag{R1}
\]
In particular density $\ge 2L/X$ in a single coset suffices for strict product growth. If $C$ lies in $r\le X/(8L)$ such cosets, at most half of $A$ exceeds P6's collision threshold (34). This allows arbitrary heights, gaps, negative exponents, ramification and arbitrary $B$.

**Proof of the mass bound.** Let $\mathcal O$ be the valuation ring. Normalize each $x\in A$ uniquely as $q^s u$, $s\in\mathbb Z$, $u\in\mathcal O\setminus q\mathcal O$, by taking $s=\lfloor\nu(x)/\nu(q)\rfloor$. The distinct $u$ form a dictionary of size $\le N$. Fix digits representing $\mathcal O/q\mathcal O$, including zero. Successive residues, subtraction and division by $q$ give unique prefixes. A finite depth distinguishes all dictionary entries since $\nu(q)>0$.

At each prefix count the entries in each next-digit child. Predict a largest child with fixed tie breaking. Call the position busy if the largest share is $\le 1-1/K$. On a given path mark every busy position and every wrong prediction outside busy positions. Busy steps reduce the remaining population by a factor at most $1-1/K$, so there are at most $K\ln N$ of them. Each other marked step leaves a share $<1/K$, so at most $\log_K N$ occur.

For $q^s u$ shift its marks by $s$ and also mark its start $s$. Its mark set has size at most $M$. If $H$ is nonempty, draw $h$ independent uniform entries of $H$. Conditional on their $u$'s, the shifts are independent and each uniform on at least $L$ choices. Two shifted sets intersect with probability at most $M^2/L$ by fixing the first shift. Since $\binom h2M^2/L<1/2$, a fraction $>1/2$ of ordered tuples have disjoint mark sets, even allowing repeats in the draw.

**Recovering a tuple.** Given its sum, scan positions from the least possible shift through the largest shift plus the distinguishing depth. Subtract all digits already decoded and reduce the residual divided by the current power of $q$ modulo $q$. This accounts for carries. Started entries have known prefixes. Unstarted entries predict zero.

If a started entry is busy, it is unique and all others predict correctly, so subtraction recovers its digit. Otherwise at most one prediction differs, due to a start or a passive error. The difference is nonzero in the residue ring because distinct representatives differ there. A passive error means a wrong prediction at a nonbusy position. The discrepancy signals exactly when to read one index in $[h]$ from a side string. This determines the digit and whether the entry starts. A start always has nonzero first digit. Only addition and subtraction are used in the residue ring.
Once the distinguishing depth is reached, all further digits are determined by the recovered representative. A padded string needs at most $\lfloor h(1+\log_K N)\rfloor$ indices. Therefore
\[
 |hA|\ge |H|^h/(2h^{h(1+\log_KN)})=|H|^h/(2h^h\sqrt N).
\]
For the reverse bound minimize $\rho=|D+A|/|D|$ over nonempty $D\subseteq B$. For any list of shifts $z_i$, let $D_i$ be the elements of $D$ contributing new points at shift $i$ in $D+\{z_i\}$. The new contribution to $D+A+\{z_i\}$ is at most $|D+A|-|(D\setminus D_i)+A|\le\rho|D_i|$, since all omitted translates already occurred. Sum and iterate with shift sets $jA$ starting at $\{0\}$. Then $|hA|\le |D+hA|\le b(a/X)^h\le a^h/N$. This proves the mass bound, also trivial for $H=\varnothing$.
Indeed $u_0=\log_2 N\ge 2^{100h^2}$ gives $N>(8h)^{2h}$ and $M\le4Ku_0$, so $\log_2(8L)\le7+(4h+2)\log_2 h+2\log_2 u_0\le3\log_2 u_0<u_0/t$. The printed tower suffices.

**Products and trimming.** Each product from $(A\setminus H)\times(C\cap\lambda q^{\mathbb Z})$ has fewer than $L$ representations since its first factors belong to one coset. This gives (R1). Write
$d_C(x)=\#\{(y,z,z')\in A\times C^2:y\ne x,\ xz=yz'\}$.
Under the $r$-coset hypothesis, at each $x$ the contribution from $y\notin H$ is at most $crL\le cX/8$ by fixing $z$ and the coset of $z'$. By swapping the two input pairs, the total from $H$ into its complement is at most $|H|cX/8$. Thus at most $|H|$ outside vertices have degree $>cX/4$, and fewer than $a/2$ vertices in all. This includes the strict threshold in (34).

For even $N$ above cutoff take $A=B=[N]=\{1,\ldots,N\}$, $C=\{2^j,3\cdot2^j:0\le j<N/2\}$, $q=2$. The sum alternative fails at $n=2$, the orders on $C$ repeat and $r=2$ works. For $C=[N]$, $r=N/2$ is excluded. At $rL=X/8$ the proof still works because bad degrees use $>$. The finite-field control has no $q$ of positive order.

### R6e · Several independently valued generators

**PROVED-FULL [theorem | unchecked | class] · exec: false.** Still assume sum failure. Suppose
\[
 C\subseteq\lambda\{\prod_{i=1}^s q_i^{j_i}:0\le j_i\le N,\ j_i\in\mathbb Z\},\qquad
 \nu_i(q_i)>0,\quad \nu_i(q_j)=0\quad(j\ne i)
\]
for finite places $\nu_i$, $1\le s\le N$, $\lambda\ne0$. Keep $h=2t$ but now put
$D=N(1+4sN)^{s-1}\le N^{3s},\ K=h^{6hs},\ M=1+\lceil4K\ln D\rceil,\ P_*=(8sh^2M^3)^s$.
If $N>(8sh)^{2h}$ and $8P_*\le X$, then **(34) holds and $|AC|>3ac/(4P_*)$**. In particular the printed cutoff suffices for $s=2$. For $u_0=\log_2N\ge2^{100h^2}$ one has $M\le32Ku_0$, $\log_2 M\le2\log_2 u_0$, $\log_2(8P_*)\le13\log_2 u_0<u_0/t$. This includes the square grid $2^i3^j$, where a single-axis cover can miss R6a's budget.

**Weighted prefixes.** For each $i$ normalize $A$ in base $q_i$ as above. At every normalized representative $u$ put atoms
$u\prod_{j\ne i}q_j^{k_j}$ for all integral $k$, of weight $\theta^{-\sum |k_j|}$, $\theta=1+1/(2sN)$. Count duplicates with multiplicities. Each direction has mass $1+2/(\theta-1)=1+4sN$, so the total is at most $D$ and the original path has mass at least one. Use mass instead of counts in R6a's predictor and mark the start plus every step whose actual child share is $\le1-1/K$. This includes all busy steps and passive errors. Even relaxing to $\le1-1/(4K)$ gives at most $M$ marks by telescoping shares. Use original representatives alone to set the distinguishing depth.

Write $E_i(x),E_i^+(x)$ for ordinary and relaxed marks **after** shifting by the start. If $y/x=\prod q_j^{\delta_j}$ with $|\delta_j|\le N$, then
\[
 E_i(y)\subseteq\delta_i+E_i^+(x).
\]
Indeed the normalized ratio is a local unit. Multiplication by it bijects prefix balls and their children, and translates atom indices by $(\delta_j)_{j\ne i}$ with weight ratios between $1/2$ and $2$ since $\theta^{sN}<2$. Thus a total sibling share at least $1/K$ at $y$ pulls back to at least $1/(4K)$ at $x$. Starts translate exactly.

**Concentration from sum failure.** Let $\Gamma_i$ contain positions in at least $a/(8sh^2M)$ ordinary mark sets. Then $|\Gamma_i|\le8sh^2M^2$. If at least $a/(4s)$ elements avoid it, draw $h$ entries independently from these avoiders. Given one draw, another intersects its marks with probability at most $1/(2h^2)$ by union over at most $M$ positions. Thus more than half the tuples have disjoint marks. The same decoding uses at most $h(1+\log_K D)$ indices because passive errors shrink mass by a factor $>K$. The string count is at most $h^h\sqrt N$. The two sum estimates in R6a force at most $2^{1/h}haN^{-1/(2h)}<a/(4s)$ avoiders, a contradiction.

Consequently more than $3a/4$ elements $y$ meet $\Gamma_i$ in every direction. For fixed $x\in A,z\in C$, a representation $xz=yz'$ by such $y$ forces each exponent difference into $\Gamma_i-E_i^+(x)$, of size $\le8sh^2M^3$. There are at most $P_*$ possible $y$ and each fixes $z'$. Counting products on these typical elements gives the claimed lower bound. For degrees, replace $crL$ in the symmetric argument of R6a by $cP_*\le cX/8$. No independence between places is assumed. Coincident directions such as $2,4$ fail the place hypothesis.

### P6 B1 and R6b · Formal programs and spectral attainment

**P6 B1 (719–778) PROVED-FULL [theorem | unchecked | universal] · exec: false.** Over one fixed field, write $U\succeq V$ for restriction by three local linear maps, $+$ for direct sum and multiplication for regrouped tensor product. $D(m)$ is the full diagonal of size $m$, $D_{ij}(m)$ shares the index only between legs $i,j$. Write $M_m=D_{12}(m)D_{23}(m)D_{31}(m)$. Rank $R$ is the minimum diagonal source, subrank $Q$ the maximum diagonal target. Tildes denote root limits of powers (submultiplicativity for rank, supermultiplicativity for subrank, with zero treated separately). A spectral point is nonnegative, monotone, additive, multiplicative and sends $D(m)$ to $m$. Each flattening rank qualifies.
In `MatrixExponent.lean` 22–45,76–108,123–132 every add, subtract or multiply costs one. For formal polynomials the output bilinear parts lie in the span of at most two new products per multiplication. In $(fg)_{11}$ only $f_{10}g_{01}+f_{01}g_{10}$ create new ones. Collect output coefficients as the third factors. Hence matrix tensor rank is $\le2\,\mathrm{cost}$, also over finite fields. No polynomial-function identification is used.

Conversely a fixed rank-$r$ algorithm on side $m\ge2$ recurses on blocks, with left forms before right forms. The scalar recurrence $C_j\le r C_{j-1}+6rm^2m^{2(j-1)}$ counts two input transforms and one output transform. Flattening gives $r\ge m^2$. Pad to $m^j$ and absorb $j+1$ into each positive exponent slack. Taking $m=2^k$, using $M_2^k=M_{2^k}$ and the rank lower bound at these sizes gives $\mathrm{formalOmega}(1,1,1)=\log_2\widetilde R(M_2)$.
For $p_{ij}=\log_2\phi(D_{ij}(2))\in[0,1]$, sandwich $m^k$ between consecutive powers of two to get $\phi(D_{ij}(m))=m^{p_{ij}}$ for $m\ge1$. The rounded matrix tensor is the product of three pair diagonals of sizes $\lceil N^{w_{ij}}\rceil$ (inner, column, row for 12,23,31). Taking logarithms, then $N\to\infty$, then slack to zero gives $w_+\cdot p\le\mathrm{formalOmega}(w)$ by first bounding the left side by each admissible exponent and then taking the infimum. Nonpositive weights give size one. At the origin one multiplication suffices and is necessary.

**R6b PROVED-FULL [theorem | unchecked | universal] · exec: false.** P6 conditions on (SD). Here is a paper derivation of the rank side of spectral duality for all finite three-tensors $T$ over any one field, using classical linear separation and compactness. No claim of priority.

Take the real algebra of formal tensor classes, identifying local isomorphisms, imposing $[U+V]=[U]+[V]$, $[0]=0$ and multiplying by regrouped tensor product. Use a set of coordinate representatives. Suppress brackets and write $e=D(1)$. Let $\mathcal C$ be the cone of nonnegative real combinations of $U-V$ with $U\succeq V$. It is stable under multiplication by tensors. Enlarge it to
\[
 \mathcal D=\{x:Wx\in\mathcal C\text{ for some nonzero tensor }W\}.
\]
This is a cone by multiplying witnesses together, again stable under tensor factors. Each flattening is positive on $\mathcal D$ since its value on $W$ is positive. In the original cone order $0\le U\le R(U)e$ and $e\le U$ for nonzero $U$ by taking a nonzero coordinate. Thus $p(x)=\inf\{s:se-x\in\mathcal D\}$ is finite sublinear, $p(\pm e)=\pm1$.

**Catalyst cost.** For $T\ne0$ and rational $n/m>p(T)$ clear denominators in $W(ne-mT)\in\mathcal C$. This is a finite rational linear system including the relations used. Restrict to the positive coefficient support and approximate a real solution in its rational affine space. After common scaling one gets $nW+Z\succeq mWT+Z$, with integer multiples denoting copies. Indeed write the difference as a sum of differences of lists, each positive list restricting to the negative one, including regroupings in either direction. Move the negative lists to the left. Their direct sum is $Z$.

Reusing $Z$ successively gives $sW\succeq bWT$ for $s=jn+R(Z), b=jm$, since $W\succeq e$. Iterating by tensoring with powers of $T$ gives $s^k W\succeq b^k WT^k\succeq b^k T^k$.
For nonzero $U$ and $r=R(lU)$, preparing copies in batches gives $R(U^i)\le r\lceil R(U^{i-1})/l\rceil$, so $\widetilde R(U)\le r/l$ (even $r=l$ yields at most linear growth). Hence $\widetilde R(T)^k\le R(b^k T^k)/b^k\le R(W)(s/b)^k$. Take roots, $k\to\infty$, then $j\to\infty$. This proves $p(T)\ge\widetilde R(T)$ without rank additivity or cancellation.

**Positivity step.** For $A\succeq B$, $A\ne0$, $x\in\mathcal D$ choose $W$ with $0\le Wx\le ce$ in $\mathcal C$ order. Put $S_m=(A+B)^{m-1}$. In $(A-B)S_m$ the coefficient of $Z_i=A^iB^{m-i}$ is $\binom mi(2i/m-1)$. The unsigned negative part $J$ satisfies
\[
 J\le m^{-1/2}(A+B)^m
\]
in $\mathcal C$ order. Indeed $Z_i$ increases while $(1-2i/m)_+$ decreases. Pairing indices under two independent fair binomial laws gives nonpositive covariance by summing oppositely signed differences. The mean of the decreasing factor is at most $1/\sqrt m$ by the variance. Multiplying the positive and negative lists separately by $Wx$ gives
$S_m(A-B)Wx\ge-cJ\ge-c(R(A)+R(B))S_m/\sqrt m$.
Since $W\ge e$, for every $\epsilon>0$ large $m$ makes $S_mW$ a witness for $(A-B)x+\epsilon e\in\mathcal D$. **Thus every $\mathcal D$-positive normalized linear form is nonnegative on $(A-B)x$**, by sending $\epsilon$ to zero. The case $A=0$ is trivial.

By the real Hahn–Banach theorem a linear form dominated by $p$ attains $p(T)$ on $T$ (start on its span). It is positive on $\mathcal D$ and normalized at $e$. Such positive normalized states form a compact convex set by closed constraints in $\prod_U[0,R(U)]$. Choose an extreme maximizer $f$ by taking a minimal nonempty compact face of the maximizing face. Nested intersections are nonempty and a varying coordinate would give a smaller face.

For each tensor $A$, $f_A(x)=f(Ax)$ and $R(A)f-f_A$ are positive on $\mathcal D$, the latter by the positivity step with $R(A)e\succeq A$. Normalize the two parts at $e$ and apply extremality (zero mass means the zero form by order bounds). Thus $f_A=f(A)f$. This spectral point attains $p(T)$, and every point is bounded by $\widetilde R(T)$ by applying rank on powers. Therefore $\max_\phi\phi(T)=\widetilde R(T)$, including zero. No subrank conclusion is used.

**R6c [theorem | unchecked | universal] · exec: false.** In fact $\mathrm{formalOmega}(w)=\max_\phi w_+\cdot p_\phi$ for the same spectrum. At base $m\ge2$ let $U$ be the rounded rectangular tensor. R6b gives $\log_m\widetilde R(U)\le\max_\phi w_+\cdot p_\phi+3\log_m2$. Use a rank decomposition of $U^j$ approaching that exponent per copy. Recursion works with the largest of the three leg dimensions of $U^j$ replacing $m^2$ in the square recurrence, since each is bounded by rank. At depth $k$ each wire size dominates $\lceil N^{w_i}\rceil$ for $N\le m^{jk}$. Pad to the next such power, absorb the depth factor with slack and take $j$, then $m$, arbitrarily large. P6 B1 gives the reverse bound.

### P6 T1–T3 · Exactly which certificates are sharp (112–401)

**PROVED-FULL [theorem | unchecked | class] · exec: false.** For $R\subseteq A^2$, $T_R$ sums $e_{(u,v)}\otimes e_{(b',c')}\otimes e_{(u+b',vc')}$ over $R\times B\times C$ and $Y_R$ is its output set. For any finite $U,V$ in an abelian group, over $\mathbb C$ the tensor of $(u,v)\mapsto uv$ satisfies
\[
 R(T)=\widetilde R(T)=\max_\phi\phi(T)=|UV|.
\]
Work in the subgroup generated by the labels. A character nontrivial on a chosen nonidentity element exists first on its cyclic subgroup (primitive root or value 2). Extend one generator at a time by choosing a root for the first positive power in the old subgroup, freely if none. Separation follows. Products of normalized differences $(\chi(z)-\chi(y))/(\chi(y_0)-\chi(y))$ over $y\ne y_0$ interpolate each indicator. Thus select $|UV|$ characters with invertible $E_{i,y}=\chi_i(y)$. Sum the simple tensors of their two evaluation rows with columns $i$ of $E^{-1}$ as outputs. Multiplicativity gives the desired coefficients. Disjoint output slices force the opposite bound, also on powers, and the output flattening attains it.

Use $(F,+)\times F^\times$ with $U=R,V=B\times C$. For $R\ne\varnothing$ the first two flattenings have ranks $|R|,bc$ by cancellation. The empty tensor gives zero throughout. The coefficient field matters, the indexing group can even be finite. Nonzero weights on the original first-leg labels are invertible scalings. Appending a nonzero vector to each such label admits a left inverse. Zeros restrict support, replacing labels can merge them.

For a nonempty family of $J$ nonempty effective supports $R_j$ take the labelled direct sum $\widehat T$, union $R_*$, and $Y=\bigcup Y_j$. Write $K=\max_y\#\{j:y\in Y_j\}$, $\kappa\ge K$, $\alpha=p_{13},\beta=p_{23}$. For any $l\ge1$, $\widehat T^l\succeq U$, put $Z_f=f(U)^{1/l}/\kappa$. Then
\[
 Z_\phi\le\min\{|Y|,\ (K/\kappa)|R_*|^\alpha(bc)^\beta(J/K)^{1-\alpha}\}
 \le |R_*|(bc)^\beta,\qquad Z_{\widetilde Q}\le\min(|Y|,|R_*|).
\]
Indeed the third flattening and T1 force rank $\sum|Y_j|\le K|Y|$ on the sum. Any single block is a restriction of $D_{13}(|R_j|)D_{23}(bc)$ by the output map. Fix one $(b',c')$ to see that each input occurs at most $K$ times. Thus $J\le\sum |R_j|\le K|R_*|$ and concavity gives the display. First and third flattenings bound subrank even after powers, with $\min(|R|,bc)$ for a single block. For overlapping weights $w_{j,r}$ erase by mapping $(j,r)$ to $e_r/(m_rw_{j,r})$ with $m_r$ its multiplicity and dropping $j$ elsewhere.

**Sharpness.** For $N\ge2,D=2^N$, use $A=\{2^{2^i}\}, B=\{2^{D+i}\}, C=\{2^{Di}\}$ with $0\le i<N$. Sums separate digits and products separate exponents modulo $D$. All ordered nonzero differences $2^i-2^j$ differ by sign, dyadic order or odd part. Prime 2, cost $\log2$, clipping at $D$ ($2D+1$ symbols), no infinity bins, $N$ discarded diagonal pairs and $J=N(N-1)$ singleton blocks give $K=\kappa=1$ and value $JN^{2\beta}$. This proves exponent $2+2\beta$ at that label budget. Replacing $2^i$ in the exponent of $A$ by $i$ and $D$ by $N$ gives injective outputs on $A^2$. Matching the two input legs and projecting the output realizes $D(N^2)$, attaining subrank $N^2$. The unmarked tensor is itself the two-pair source up to reindexing. No optimality for other output inequalities follows.

### P6 T4–T6 · Arithmetic growth without a price hypothesis (403–597)

**PROVED-FULL [theorem | unchecked | class] · exec: false.** Let $\nu$ be a discrete valuation injective on $C$ and $I$ the lowest fiber in $A$. Keep $\nu(u/v)\ge0$ using just its clipped sign. This retains $(a^2+\sum n_i^2)/2$ pairs by swapping unequal orders ($n_i$ are fiber sizes), discards $(a^2-\sum n_i^2)/2$ and contains $A\times I$. Equality $vz=v'z'$ for $v,v'\in I,\ z,z'\in C$ identifies $z,z'$ by order and then $v,v'$. Thus $Y_R\supseteq S\times IC$, $|P|\ge |I|c$, strict growth if $|I|>a/X$. One prime above 2 costs $\le d\log2$, three symbols, no bins or duplicate labels. There is no nontrivial homomorphism $\mathbb F_q^\times\to\mathbb Z$.

For T5 take $m\ge3$, $N=m^4,k=m^3-3,L=N-k,Q=2^{\lceil\log_2(3N+1)\rceil}$, odd $I=[1,2L-1]\cap(2\mathbb Z+1)$, $A=I\cup\{Q^i:1\le i\le k\}, B=[N], C=\{Q^i:1\le i\le N\}$. At 2 the sign rule retains $NL+k(k+1)/2$ of $N^2$. The sum intervals have lengths $2L+N-2$ and $k$ times $N$, disjoint since $Q>3N$. Products from $I$ are distinct. Among odd coefficients only $1$ can give a pure power of $Q$. On $Q^i+B$ the allowed geometric second factors are $Q,\ldots,Q^i$, so exponents extend from $N$ to $N+i$, reaching $N+k$ overall. Therefore
\[
 |S|=m^7-2m^3+4<m^7,\quad |P|=LN+k,\quad |Y_R|=|S|LN+Nk(k+1)/2>m^{14}.
\]
Indeed $|S|>m^7/2$, $LN-2m^7=m^7(m-3)+3m^4>0$. At $n=3$ the actual output exponent $15/4$ beats $7/2$ even after erasure. These inputs can exceed the printed cutoff. All valuation gains survive substitution of the Euclidean price because no price enters.

For `ManyTerms` let $h\ge2$, allow $0\in A$, and require the absolute difference of orders to be $>e\lfloor\log_3 h\rfloor$ for every pair of distinct nonzero elements at a prime above 3, $e=\nu(3)$. Subtract two multiset sums. Among nonzero coefficients of nonzero elements (absolute values $\le h$), the least-order element still gives a uniquely least weighted term. Hence all these multiplicities agree and length fixes the zero count. Thus $|hA|=\binom{a+h-1}h\ge a^h/h!$, including $A=\{0\}$. So $a^{h-1/t}\le h!\max(|hA|,|A^{(h)}|)$ with repetitions, $h!\le2^{h^2}<T_9(10^9h^4t^2+d+1)$. At $h=2$ on $A\cup B$ this gives $|S|=ab-\binom{|A\cap B|}2>ab/2$, sufficient even at $N=2^t$. For $h=3$, $\{0,1,9\}$ passes and $\{0,1,3\}$ at equality fails by $1+1+1=3+0+0$.

### P6 T7, T8 and Row 21 · What the marks omit

**T7 (599–645) PROVED-FULL [equivalence | unchecked | class] · exec: false.** In one number field the complete labelled nonzero ratio orders and embedding moduli agree iff $a'_i=\lambda\zeta_i a_i$, with common nonzero $\lambda$ and individual roots of unity. Divide each relative change by that at an anchor. All finite orders vanish, so the quotients are units. All conjugates have modulus one, so all powers have monic integral minimal polynomials of bounded degree and bounded coefficients by symmetric sums. Finitely many roots force repetition. The converse follows by cancellation. For a finite list, choose one distinguishing coordinate per inequivalent pair, then sufficient precision. This supplies no uniform price.

**T8 (647–713,925–951) PROVED-FULL [theorem | unchecked | class] · exec: false.** For $n=14,21$ the trace and norm force $\mathcal O=\mathbb Z[\sqrt{-n}]$ since $n$ is squarefree and $n\equiv2,1\bmod4$ respectively. Stability of the Hermite basis $(a,b+c\sqrt{-n})$ gives $c\mid a,b$. Scale to $(A,B+\sqrt{-n})$ with $A\mid B^2+n$. The norm divided by $A$ gives $(A,2B,(B^2+n)/A)$ and conversely. A common odd prime forces its square into $n$, and a factor 2 would require $4\mid B^2+n$. Primitivity gives $J\bar J=(A)$ by the three coefficients of joint gcd one. Proper equivalence gives an oriented similarity of ideal lattices, hence multiplication by a field element by taking the ratio on one vector, and conversely.

Choose a shortest first vector and reduce the second along it. In $|b|\le a\le c$, $3a^2\le |D|$, $|y|\ge2$ forces form value $\ge3a$. For $|y|=1$ a further shortest vector besides the axes would require $a=c=|b|$, hence $D=-3$ if primitive. Thus sign reduction $b\ge0$ at either tie fixes the representative, including exchange of axes. Testing $b^2\equiv D\bmod 4a$ gives
$-56:(1,0,14),(2,0,7),(3,\pm2,5)$ and $-84:(1,0,21),(2,2,11),(3,0,7),(5,4,5)$.
Negating $b$ interchanges the last pair only at $-56$. Thus the groups are $C_4,C_2^2$ respectively, with 2-torsion sizes 2 and 4. T1 gives invertible character changes to $D(4)$ in both cases. For finite abelian $G$, $P_l:e_g\mapsto e_{g^l}$ has rank $|G|/|G[l]|$ by counting image columns and equal kernel cosets, here 2 versus 1 for $l=2$. This mark measures torsion but supplies no discriminant bound.

**Row 21 (68–86,953–974,1095–1114) PROVED-FULL [theorem | unchecked | class] · exec: false.** Let $t_i=c_ix_i^N$ with all $c_i\ne0$, $x$ nonzero as a vector. At each place bound the maximum of $|t_i/c_i|$ by the product of maxima. Summing logs with both complex embeddings and finite weights $-\min\nu\log N\mathfrak p$ gives $Nh_F(x)-h_F(c^{-1})\le h_F(t)$. A zero coordinate has order $+\infty$. Reducing a vanishing sum after dividing by a minimum-order power requires at least two minimal terms and zero sum of their leading residues.
Over $\mathbb Q$ take $x=(1,1,1,2)$ except in the last row. Clearing inverse denominators and taking primitive maxima gives the following exact controls. The last two columns exponentiate the height excess and the coefficient-prime charge.

| $N,c$ | Six sums in lexicographic order | Excess factor | Radical |
|---|---|---:|---:|
| $7,(1,1,126,-1)$ | $2,127,-127,127,-127,-2$ | $64/63$ | 42 |
| $7,(1,-1,128,-1)$ | $0,129,-127,127,-129,0$ | 1 | 2 |
| $8,(1,1,254,-1)$ | $2,255,-255,255,-255,-2$ | $128/127$ | 254 |
| $7,(1,1,1,-2)$ with $x=(0,1,1,1)$ | $1,1,-2,2,-1,-1$ | $1/2$ | 2 |

All four signed sums vanish. Rows one and four qualify. Cancellation excludes the second, and the exponent alone excludes the third.

### P6 (30)–(33) · The two different energy tests

**PROVED-FULL [implication | unchecked | class] · exec: false.** For nonnegative weights of positive mass $W$, let $q_y$ count weighted outputs with labels erased. Then $\sum q_y=bcW$. Pairing equal outputs gives
\[
 \sum q_y^2=\sum_{(u,v),(u',v')\in R} w_{u,v}w_{u',v'}
 \#\{b_1-b_2=u'-u\}\,\#\{c_2/c_1=v/v'\}
\]
with ordered pairs in $B^2,C^2$. Cauchy gives $|Y_R|\ge (bcW)^2/\sum q_y^2$, so $\sum q_y^2<bcW^2 X^2/a^2$ suffices for $|Y_R|>a^2bc/X^2$. Since $Y_R\subseteq S\times P$, this implies the disjunction. The diagonal has at most $abc$ outputs, insufficient when $a\ge X^2$.

For $G=\{x\in A:d_C(x)\le cX/4\}$, count diagonal and other product collisions separately. Then $E_\times(G,C)\le |G|c(1+X/4)$. If $|G|\ge a/2$, Cauchy gives $|P|\ge ac/(2+X/2)>ac/X$ for $X>4$. At $X=4$ this last comparison is equality. No proof of retention for unrestricted $C$ was submitted.

### R6d · Remote exact replay

**EXACT-COMPUTED [theorem | unchecked | finite_test] · exec: true.** The following is the full finite certificate, run on the shared AWS worker with Python 3.12.3, `python3 -Bu`, assertions enabled. SHA-256 covers the Python block alone including its final LF. Integers, finite sets and exact quotients suffice. No random sampling or floating-point decisions.
For mixed inputs the valid second factors at a given sum are nested by the first factor's order. Enumerating all sums and their maximum orders therefore avoids constructing the full tensor without dropping outputs. The signed control counts every product. The form loop exhausts the reduced range. The spacing test uses powers of three plus decoys and requires eligible tuples. The digit test stores the sum and the ordered side string for **every** ordered triple with disjoint marks. This diagnostic uses a smaller branching threshold $K=3$. All normalized representatives start with digit one. The bit length suffices to separate them. It checks injectivity directly and seeks collisions among excluded triples. The final loops exhaust nonempty supports and distinct support pairs on the displayed grid.
```python
from collections import Counter
from itertools import product, combinations, combinations_with_replacement as multisets
from math import comb, gcd, isqrt
def energy(A,C):
    p=Counter(x*z for x in A for z in C)
    return len(p),sum(v*v for v in p.values()),[sum(p[x*z]-1 for z in C) for x in A]
def v(x,p=2):
    j=0
    while x%p==0: x//=p; j+=1
    return j
for m in (2,3,4):
    N=m**4; k=m**3-3; L=N-k; Q=1<<(3*N).bit_length()
    A=list(range(1,2*L,2))+[Q**i for i in range(1,k+1)]
    B=range(1,N+1); C=[Q**i for i in B]
    P,E,d=energy(A,C)
    V={x:(x&-x) for x in A}
    R=[(x,y) for x in A for y in A if V[x]>=V[y]]
    tops={s:max(V[x] for x in A if s-x in B) for s in {x+b for x in A for b in B}}
    S=len(tops)
    Y=sum(n*len({y*z for y in A if V[y]<=t for z in C}) for t,n in Counter(tops.values()).items())
    assert (len(R),S,P,Y)==(N*L+k*(k+1)//2,m**7-2*m**3+4,N*L+k,S*N*L+N*k*(k+1)//2)
    assert E==(L-1)*N+L*(k+1)**2+k*(k+1)*(2*k+1)//3 and S<m**7<P and Y>m**14
    print("mix",m,S,P,Y,E,sum(4*x>N*m for x in d),min(x for x in d if x))
A=[x for x in range(-256,257) if x]
P,E,d=energy(A,A)
print("signed",len({x+b for x in A for b in range(1,513)}),P,min(d),sum(x>1024 for x in d))
for D in (-56,-84):
    print(D,[(a,b,c) for a in range(1,isqrt(-D//3)+1) for b in range(-a,a+1)
          for c,r in [divmod(b*b-D,4*a)] if not r and a<=c and gcd(a,b,c)==1
          and (b>=0 or abs(b)<a<c)])
for h in range(2,6):
    eligible=0
    for U in combinations([0]+[(-3)**i for i in range(9)]+[-1,3,9*5],5):
        T=[v(x,3) for x in U if x]
        if all(3**abs(i-j)>h for i,j in combinations(T,2)):
            eligible+=1
            assert len({sum(w) for w in multisets(U,h)})==comb(len(U)+h-1,h)
    assert eligible
assert len({sum(w) for w in multisets([0,1,3],3)})<10
def check(q,U,S,K,h):
    # mark shifted starts, busy nodes and passive exceptions independently of sums
    rows=[]
    for u,s in product(U,S):
        marks={s}; exceptions={s}
        for j in range(1,max(U).bit_length()+1):
            T=Counter((w//q**j)%q for w in U if (w-u)%q**j==0)
            k,n=T.most_common(1)[0]
            if K*n<=(K-1)*T.total(): marks.add(s+j)
            elif k!=(u//q**j)%q: marks.add(s+j); exceptions.add(s+j)
        rows.append((u*q**s,marks,exceptions))
    seen=set(); clash=False; outside=set()
    for w in product(rows,repeat=h):
        key=(sum(x[0] for x in w),tuple(i for j,i in sorted((j,i) for i,x in enumerate(w) for j in x[2])))
        if any(a[1]&b[1] for a,b in combinations(w,2)):
            if key in outside: clash=True
            outside.add(key)
        else:
            assert key not in seen
            seen.add(key)
    assert seen and clash
    print("digits",q,len(seen),clash)
for q in (2,3,4):
    check(q,[1+i*q for i in (0,1,2,3,4,8,16,32)],range(7),3,3)
A=(-1,1,2); B=(0,2); C=(-1,1,2)
pairs=list(product(A,A)); cols=list(product(B,C))
def out(r,s): return r[0]+s[0],r[1]*s[1]
def cells(R): return {out(r,s) for r in R for s in cols}
F=[{r for j,r in enumerate(pairs) if i>>j&1} for i in range(1,1<<len(pairs))]
for U in F:
    w={r:abs(r[0]-r[1])+1 for r in U}
    f=Counter()
    for r,s in product(U,cols): f[out(r,s)]+=w[r]
    g=sum(w[r]*w[t]*sum(b-b1==t[0]-r[0] for b,b1 in product(B,repeat=2))*
          sum(c1*t[1]==c*r[1] for c,c1 in product(C,repeat=2)) for r,t in product(U,repeat=2))
    assert sum(z*z for z in f.values())==g
for U,V in combinations(F,2):
    Y,Z=cells(U),cells(V); K=1+bool(Y&Z)
    assert len(U)+len(V)<=K*len(U|V) and len(Y)+len(Z)<=K*len(Y|Z)
print("weighted",len(cells(pairs)))
```

The mixed outputs $(m,|S|,|P|,|Y|,E,\#\mathrm{bad},\min d_{>0})$ were $(2,116,181,20656,666,6,65)$, $(3,2137,4641,9890829,49961,25,1644)$ and $(4,16260,49981,812183296,954306,62,13725)$. At $m=2$ the exact output test works although $LN>2m^7$ fails, which explains the proof's lower limit.
The signed output was $(1024,35336,1532,512)$, the reduced lists were exactly T8's, and the digit image sizes at bases $2,3,4$ were $19428,3072,7680$ with excluded collisions in each case. The weighted grid had 25 distinct outputs. Exit 0. Stdout SHA-256 `7520e5ee71559fe962bd0369d0345a1a5ffb982c21abc572db7d59df0556c334`. These are finite checks only. The preceding proofs stand independently.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**P6 C1–C2 (780–887) CONDITIONAL [implication | unchecked | class] · exec: false.** For the numerical calibration only, use
`[trusted_external_import | openai/math@0a7d702b | OAI.LinearAlgebra.SpectralBooks.square_exponent]` and
`[trusted_external_import | openai/math@0a7d702b | OAI.LinearAlgebra.SpectralBooks.rectangular_exponent]`
at $\mathbb C$ (`ComparatorChallenges/MatrixExponent.lean` SHA-256 `a56cd2267e261903bb62e18eaa4f4663c81dfea83510f20eb19617a42e640534`). The dual declaration is unused. P6 proves compact attainment but assumes equality (SD) or a point with $\phi(M_2)=2^{9/4}$. R6b would supply (SD) after audit. A formal transfer from the program model and kernel replay remain outstanding.

With square equality $\sum p_i=9/4$, B1 already gives a supporting vector. Near the square the active formula simplifies to $(x+y+z)/2+(xy/z+yz/x+zx/y)/4$, independent of sorting. Its gradient forces each $p_i=3/4$. For deficit $\eta=9/4-\sum p_i$, varying one weight by $\pm s$ gives residuals $s^2/(4(1\pm s))$ beyond the linearization. Thus $|p_i-3/4|\le\eta/s+s/2$ for **positive** $s\le1/2$. Taking $s=\sqrt{2\eta}$ gives (29) for $0<\eta\le1/8$. At $(1,1,1/2)$ the clipped correction vanishes and $2>15/8$. On a coordinate plane Lean division by zero gives zero correction.

With common unit $\delta$, $\ell_i=\delta p_i$ gives $\delta/\sum\ell_i=4/9$. Adding the unformalized Euclidean half-perimeter premise gives the comparison $4/3$ versus $3/2$ at unit prices, ratio $8/9$. At balanced size $N$ the direct, labelled and subrank exponent ceilings are respectively $(3,7/2,2)$ at $p_i=3/4$ and $(8/3,10/3,2)$ under **formal substitution** $p_i=2/3$. No Euclidean spectral realization follows. The strict target exponent $4-2/t$ therefore excludes the three square routes for $n\ge1$, $n\ge3$ and $n\ge0$ respectively. T5 exceeds $7/2$ via actual output rank, unchanged by either price.

**Rows still open [implication | unchecked | class] · exec: false.** The following are promotion requirements.
- **19.** Remove the restrictions on $C$ in R6a or otherwise prove strict growth for every permitted triple. The separate weak many-term clause needs all $h\ge2$ and arbitrary nonempty $A$, including zero. The spacing argument alone cannot supply it.
- **09.** `ClassGroupsAndFields.lean` 30–39,53–68,80–96,104–138 requires both systems. For $l>0$ the torsion cap is $C|\Delta|^{1/(g+1)}$. Five exponentials take exact degree $d$, arbitrary $g$, $C=F_5((d+1)l,g)$ where $F_5(z,g)=T_5(2^{7(z+4)^4}(g+1)^6)$. Six require degree and $l$ at most $g$, $C=T_6((g+2)^{27})$. Both also count finite sets of actual subfields of degree $d$ (five uses $F_5(d,g)$, six $d\le g$). The four powers are $m^{1/(g+1)}$ for support dividing $m$, $D^{1/(g+1)}$ at exact absolute discriminant, $X^{1+1/(g+1)}$ up to discriminant $X$, and $X^{1/j+1/(g+1)}$ when every nonzero permutation index is at least $j$. Here $m,D,j>0$, $X\ge1$. Each isomorphism class costs $d/|\operatorname{Aut}_{\mathbb Q}K|$ copies by the equal-image fibers of embeddings. T8 gives none of these estimates.
- **21.** `FourTermEquation.lean` 14–27 requires every number field, $N\ge7$, $N\ne8$, nonzero coefficients, vanishing signed sum and no cancelling pair. Bound the excess by $\mathrm{ack}(13,28)\sum_{\exists i:\nu_{\mathfrak p}(c_i)\ne0}\log N\mathfrak p+\mathrm{ack}(13,[F:\mathbb Q]+29)(1+\log|\Delta_F|)$. Multiplicative valuation unequal to 1 is order unequal to zero. Primes appearing only in the point are uncharged. Even a hypothetical slope change $2\cdot8/9$ leaves $1/36$ above $7/4$, needing a further factor $\le63/64$ or initial slope $\le63/32$.

## 3. HUNCHES & UNEXPLORED BRIDGES

**P6 H1 (1014–1034,1256–1263) [conjecture | unchecked | class] · exec: false.** At the printed cutoff, does $|S|\le ab/X$ imply $\#\{x:d_C(x)>cX/4\}\le a/2$ without any geometric cover? Start with $n=2$. R6e pays for a separate distinguishing place per exponent and a bounded range for every unit translation. Try replacing the box by a probability distribution on unit translates whose mass changes by a bounded factor under $C/C$. The needed cost is the logarithm of its reciprocal mass at identity, together with a bound on how many ratios share the detected orders. Neither is controlled for general $C$.

## 4. FAILED / REFUTED / NEGATIVE REGISTER
All entries below are **REFUTED [counterexample | unchecked | class] · exec: false** for the specified extension or sentence. The signed finite count alone uses the R6d computation. None refutes an archive statement.

**R6 correction to P6 line 1028.** “Fewer than $k+1$” is false for the displayed rule. In T5 the only nonisolated coefficients are $Q^i$, $0\le i\le k$, including $1$. For each of them
\[
 d_C(Q^i)=kN-\tfrac12[i(i+1)+(k-i)(k-i+1)]\ge k(N-(k+1)/2)>Nm/4
\]
since $k\ge8m^3/9$, $k+1<N$. Every other odd element has degree zero. **Exactly $k+1=m^3-2$ fail**, still fewer than $N/2$. At $m=3$ the minimum is 1644 against $243/4$. The symbolic correction persists above the tower. Likewise $W>0$ is required in P6 line 895. One zero-weight singleton gives $0/0$. With all blocks empty $K$ is undefined, so drop empty blocks and treat the zero tensor separately.

**R6d [counterexample | unchecked | finite_test] · exec: true for the exact product count.** At $n=2,N=512$, $A=C=\{\pm1,\ldots,\pm256\},B=[512]$, $|S|=1024$ and $|P|=35336>32768$. Yet every degree exceeds 1024. Indeed $y=-x$ gives $512$ collisions and $y=\pm z$ gives two more for each $z\ne\pm x$, hence at least 1532. This rules out stripping the tower even with $X>4$ and strict product growth. H1 above the gate remains unrefuted.

**P6 R0 (5–55).** For even $N\ge8$, $n=2$, $A=B=[N],C=\{2^i:0\le i<N\}$, $|S|=2N-1<N^{5/3}$. A dyadic chain of length $l$ contributes $N+l-1$ products, giving $|P|=N(N+1)/2>N^{5/3}$ since $N+1-2N^{2/3}=X^2(X-2)+1$. Thus
$\max_R|Y_R|=|S||P|=N^3+(N^2-N)/2<2N^3\le N^{10/3}$, with maximum at $R=A^2$. At 8 the counts are 15 and 36 against 32, whereas T4's lower bound 32 alone misses strictness. This defeats universal output and (31) certificates at arbitrarily large sizes. Taking all three sets equal to the displayed powers exchanges the counts by binary uniqueness. With $B=\{0\}$ the output product $N(2N-1)<N^{7/3}$ also fails although $N>N^{2/3}$.

**P6 energy barrier (1038–1079).** The $L-1$ isolated coefficients and convolution of lengths $k+1,N$ give
$E_\times(A,C)=(L-1)N+(N-k)(k+1)^2+k(k+1)(2k+1)/3$.
The $k$-term geometric subset alone gives $(N-k+1)k^2\ge(m-1)(8/9)^2m^9>m^9=N^{9/4}$. Thus sum failure does not force low untrimmed energy. Use $ab/X$ for the sum threshold, since $ac/X$ agrees only when $b=c$.

**P6 markers and phases.** For $A=\{1,2\},B=\{0\},C=\{1\}$ the two off-diagonal singleton blocks have $K=1$ but second flattening drops from 2 to 1 under erasure. Opposite weights on a repeated singleton can cancel entirely. Taking $A=C$ as $N$ consecutive powers of 3 at 2 destroys separation on $C$, and $N$ consecutive powers of 2 destroy constant valuation on all of $A$. Both give $2N-1<N^2$ for $N>1$.

Against $B=[N]$, scaling $[N]$ by $N+1$ preserves ratios but grows the sum from $2N-1$ to $N^2$. For $6\mid N$ multiply only the odd inputs by a primitive cube root $\zeta$, fixing 2. For $N\ge6$ the new sum has $2N-2$ real outputs and $N^2/2$ distinct nonreal ones, with identical input ratio magnitudes. Taking $C=\{\zeta^i2^j:0\le i<3,0\le j<N/3\}$ preserves the product set.

In $\mathbb Q(\zeta)$, $N=7$, all $x_i=1$, compare $c=(1,1,2\zeta,2\zeta^2)$ and $(1,-1,2,-2)$. Both coefficient sums vanish and the vectors have identical magnitude records, excess $-2\log2$. Only the first has no cancelling pair (pair values $2,\pm\sqrt{-3},-2$). Leading residues at a prime over 5 distinguish them. This is an admissibility obstruction only.

## 5. DO-NOT-REDO & KILL CRITERIA

- **A.** If $4/9$ is extended to every triangle, reject $16/9<2$ at $(1,1,2)$ since the full bit restricts to each pair. Actual flattening points already give $(1,1,0)$. If pricing $W=e_{100}+e_{010}+e_{001}$ from diagonals, require a separate theorem. Its pencil $\left(\begin{smallmatrix}t&s\\s&0\end{smallmatrix}\right)$ has only one rank-one line, forcing rank 3 despite all flattenings 2. This alone leaves its spectral price unknown.
- **B.** If a strict Row 19 proof uses only field-independent incidence identities, test $A=B=C=\mathbb F_q^\times$, $N=q-1\ge2,n=2$. Sizes $N+1,N$ both fall below $N^{5/3}$, including $q=3$. Require the missing arithmetic input.
- **C.** If copying labels, charge $J,K,\kappa$ and prove erasure. If inferring Sidon from valuation vectors, stop at $5+13=7+11$ or the squarefree cube with $2^r$ inputs and $3^r$ products. At 2 even distinct orders allow $2+4=3+3$. If dropping mark separation in R6a, $1+3=2+2$ illustrates overlapping starts.
- **D.** If reading an integral two-row image index from projective data, scaling by 32 multiplies the index by $32^2$ without changing the projective class.
- **E.** If a slice omits a clause, tower, field, sign, zero or weight guard, withhold closure. If certifying via (31) or the untrimmed energy premise universally, apply R0 or T5 first. Never equate a rank maximum with a subrank minimum.

### Claim cards for coordinator pinning
```claim-json
{"id":"CLM-W22-P6-001","rev":1,"rows":[19],"bin":1,"wall":"O","title":"R6a · Heavy geometric cosets under sum failure","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Row 19, $t=n+1$, $X=N^{1/t}$ above its printed cutoff, $|A+B|\\le ab/X$, $\\nu(q)>0$, $h=2t$, $L=h^2(1+(h^{2h}+1)\\lceil\\log_2N\\rceil)^2$.","statement_tex":"The mass of $A$ on $q^{\\mathbb Z}$ cosets of occupancy at least $L$ is $<a/4$. Density $\\ge2L/X$ of $C$ in one coset suffices for $|AC|>ac/X$. A cover of $C$ by $\\le X/(8L)$ cosets gives (34).","open_gap_tex":"No general cover.","constants_exact":["2L/X","8L"],"scope_counterexample":"Arbitrary gaps and heights, fixed ratio.","next_target":"Try simultaneous carries in the side-string reconstruction.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-002","rev":1,"rows":[19],"bin":1,"wall":"O","title":"R6e · Several valuation directions","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Row 19 with sum failure, $t=n+1,h=2t,X=N^{1/t}$. $C$ lies in a scaled box of exponents $0,\\ldots,N$ on $1\\le s\\le N$ generators separated by finite places as in R6e.","statement_tex":"For $K=h^{6hs},D=N(1+4sN)^{s-1},M=1+\\lceil4K\\ln D\\rceil,P_*=(8sh^2M^3)^s$, $N>(8sh)^{2h},8P_*\\le X$, fewer than $a/2$ degrees exceed $cX/4$ and $|AC|>3ac/(4P_*)$.","open_gap_tex":"An arbitrary quotient set may require too many directions.","constants_exact":["1+4sN","8P_*"],"scope_counterexample":"A scaled subset of the two-prime box works at the printed cutoff.","next_target":"Check weighted sibling transport and exceptional-set summation.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-003","rev":1,"rows":[9,19],"bin":1,"wall":"O","title":"R6b · Spectral maximum from restriction","three_axis":"[theorem | unchecked | universal]","status":"qualified","exec":false,"hypotheses_tex":"Finite three-tensors over one field, ordinary restriction, direct sum, regrouped product and all additive normalized spectral points.","statement_tex":"$\\widetilde R(T)=\\max_{\\phi}\\phi(T)$ via a cone with tensor witnesses and binomial error $1/\\sqrt m$.","open_gap_tex":"Paper derivation needs independent scrutiny.","constants_exact":[],"scope_counterexample":"No subtraction rule assumed for restriction.","next_target":"Audit rational realization, reuse of the auxiliary tensor and positivity.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-004","rev":1,"rows":[19],"bin":1,"wall":"O","title":"P6 B1 and R6c · Formal support function","three_axis":"[theorem | unchecked | universal]","status":"qualified","exec":false,"hypotheses_tex":"Same field throughout. Formal polynomial programs with ceiling dimensions and positive slack.","statement_tex":"P6 proves square $\\mathrm{formalOmega}=\\log_2\\widetilde R(M_2)$ and $w_+\\cdot p\\le\\mathrm{formalOmega}(w)$. R6c gives equality after maximizing over the same spectrum.","open_gap_tex":"Formalization pending.","constants_exact":[],"scope_counterexample":"Negative weights give wire size one.","next_target":"Check padding and slack also for rectangular powers.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-005","rev":1,"rows":[9,19],"bin":1,"wall":"O","title":"P6 T1–T2 · Exact incidence rank","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Finite subsets $U,V$ of an abelian group over complex tensor coefficients.","statement_tex":"For their product tensor $R(T)=\\widetilde R(T)=\\max_\\phi\\phi(T)=|UV|$. Invertible first-leg weights or retained nonzero first-leg marks preserve this on effective support.","open_gap_tex":"No arithmetic growth from rank identity alone.","constants_exact":[],"scope_counterexample":"Includes finite indexing groups over complex coefficients.","next_target":"Check extension and inverse character matrix orientation.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-006","rev":1,"rows":[19],"bin":1,"wall":"O","title":"P6 T3 · Charged families","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Nonempty labelled family of effective supports $R_j$, output multiplicity $K$, $\\kappa\\ge K$, $l\\ge1$, $(\\bigoplus_j T_{R_j})^l\\succeq U$, $\\beta=p_{23}$.","statement_tex":"$\\phi(U)^{1/l}/\\kappa\\le\\min(|Y|,|\\bigcup R_j|(bc)^\\beta)$. For asymptotic subrank replace $(bc)^\\beta$ by one. Balanced exponents $2+2\\beta$ and $2$ are sharp.","open_gap_tex":"No assertion about other transfer inequalities.","constants_exact":[],"scope_counterexample":"Singleton order cells realize the labelled exponent.","next_target":"Challenge overlaps before erasure.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-007","rev":1,"rows":[19],"bin":1,"wall":"O","title":"P6 T4–T5 · Sign of one valuation","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Row 19 inputs, $\\nu$ injective on $C$, $I$ the lowest fiber in $A$, $R$ cut by $\\nu(u/v)\\ge0$.","statement_tex":"$|Y_R|\\ge|S||I|c$ and $|AC|\\ge |I|c$. For the mixed family $N=m^4,m\\ge3$ of T5, $|S|<m^7$ but $|Y_R|=|S|LN+Nk(k+1)/2>m^{14}$.","open_gap_tex":"Single-fiber test may miss strictness.","constants_exact":[],"scope_counterexample":"At N equal to eight in R0 the input estimate ties.","next_target":"Retain exact output multiplicities.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-008","rev":1,"rows":[19],"bin":1,"wall":"O","title":"P6 T6 · Spaced many-term sums","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Nonempty $A$ in a number field, $h\\ge2$, pairwise order gaps on nonzero elements $>\\nu(3)\\lfloor\\log_3 h\\rfloor$ above 3.","statement_tex":"$|hA|=\\binom{|A|+h-1}h$, giving the weak many-term comparison with $h!$.","open_gap_tex":"No unrestricted spacing.","constants_exact":[],"scope_counterexample":"Zero allowed and fixed by length.","next_target":"Test the gap equality at h equal to three.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-009","rev":1,"rows":[19,21],"bin":1,"wall":"O","title":"P6 T7 · Complete ratio data","three_axis":"[equivalence | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Two indexed configurations of nonzero elements of one number field.","statement_tex":"Complete ratio orders and all conjugate moduli coincide iff $a'_i=\\lambda\\zeta_i a_i$ for one common scale and individual roots of unity.","open_gap_tex":"No uniform bin cost.","constants_exact":[],"scope_counterexample":"Finite truncations can identify less.","next_target":"Require phases and a scale anchor for reconstruction.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-010","rev":1,"rows":[9],"bin":1,"wall":"O","title":"P6 T8 · Power operator","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Finite abelian $G$, integer $l>0$, $P_l e_g=e_{g^l}$.","statement_tex":"$\\operatorname{rank}P_l=|G|/|G[l]|$. At discriminants $-56,-84$ both bare tensors are $D(4)$ but the square-map ranks are 2 and 1.","open_gap_tex":"No discriminant estimate.","constants_exact":[],"scope_counterexample":"Counts of actual subfields remain separate.","next_target":"Check the boundary forms and inverse classes.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-011","rev":1,"rows":[21],"bin":1,"wall":"O","title":"P6 · Relative one-copy bound","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Number field, $x\\ne0$ as a vector, $c_i\\ne0$, $t_i=c_ix_i^N$, $N\\ge7$.","statement_tex":"$Nh_F(x)-h_F(c^{-1})\\le h_F(t)$ with relative heights.","open_gap_tex":"The coefficient-prime and discriminant budget is open.","constants_exact":[],"scope_counterexample":"Zero coordinates allowed.","next_target":"Retain signed residues and all six pair sums.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-012","rev":1,"rows":[19],"bin":1,"wall":"O","title":"P6 (33) · Promotion from controlled degrees","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"$X=N^{1/(n+1)}>4$, $|G|\\ge a/2$ at degree cutoff $cX/4$.","statement_tex":"$|AC|\\ge ac/(2+X/2)>ac/X$.","open_gap_tex":"For general sum failure the premise is H1.","constants_exact":[],"scope_counterexample":"At X equal to four the strict comparison ties.","next_target":"Control exceptional input mass.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-013","rev":1,"rows":[19],"bin":2,"wall":"O","title":"P6 C1–C2 · Conditional calibration","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Square-attaining point at $2^{9/4}$ over the complex field and imported rectangular formula.","statement_tex":"All three $p_i=3/4$. The formal labelled ceiling exponent is $7/2$. With the unformalized Euclidean premise the price ratio is $8/9$.","open_gap_tex":"The numerical calibration uses imports and the comparison needs geometry.","constants_exact":["3/4","7/2","8/9"],"scope_counterexample":"The same gradient is not asserted at a coordinate plane.","next_target":"Audit R6b separately from numerical imports.","requires":["OAI.LinearAlgebra.SpectralBooks.square_exponent","OAI.LinearAlgebra.SpectralBooks.rectangular_exponent"],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-014","rev":1,"rows":[19],"bin":4,"wall":"O","title":"P6 R0 · Balanced two-copy failure","three_axis":"[counterexample | unchecked | class]","status":"refuted","exec":false,"hypotheses_tex":"Even $N\\ge8$, $n=2$, $A=B=[N]$, $C=\\{2^i:0\\le i<N\\}$.","statement_tex":"$|S|<N^{5/3}<|P|$ while $\\max_R |Y_R|=N^3+(N^2-N)/2<N^{10/3}$.","open_gap_tex":"The disjunction holds.","constants_exact":[],"scope_counterexample":"Survives the printed cutoff.","next_target":"Attack products directly.","requires":[],"kills":[{"target":"Universal two-copy certificate","instance":"Intervals and dyadic powers","keeps":"Balance and sum failure","drops":"Stronger output growth"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-015","rev":1,"rows":[19],"bin":4,"wall":"O","title":"P6 T5 · Untrimmed energy failure","three_axis":"[counterexample | unchecked | class]","status":"refuted","exec":false,"hypotheses_tex":"T5 mixed inputs, $n=3,N=m^4,m\\ge3$.","statement_tex":"$|S|<N^{7/4}$ and $E_\\times(A,C)>N^{9/4}$.","open_gap_tex":"No contradiction to H1.","constants_exact":[],"scope_counterexample":"The product alternative holds.","next_target":"Separate exceptional vertices.","requires":[],"kills":[{"target":"Low raw energy from sum failure","instance":"Mixed geometric tail","keeps":"Balance and sum failure","drops":"Uniform untrimmed energy cap"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-016","rev":1,"rows":[19],"bin":4,"wall":"O","title":"R6 · Strict removal-count correction","three_axis":"[counterexample | unchecked | class]","status":"refuted","exec":false,"hypotheses_tex":"P6 line 1028 applied to T5 and its prescribed degree filter, $m\\ge3$.","statement_tex":"Exactly $k+1=m^3-2$ inputs fail, contradicting the strict count below $k+1$.","open_gap_tex":"The half-retention statement survives.","constants_exact":[],"scope_counterexample":"Includes arbitrary large m.","next_target":"Use the exact count.","requires":[],"kills":[{"target":"Strictly fewer than k+1 removals","instance":"All powers including one","keeps":"Specified T5 filter","drops":"Claimed strict upper bound"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-017","rev":1,"rows":[9,19],"bin":1,"wall":"O","title":"R6d · Exact finite replay","three_axis":"[theorem | unchecked | finite_test]","status":"qualified","exec":true,"hypotheses_tex":"The inline Python block on the listed finite domains.","statement_tex":"At $m=3$ the mixed counts $(|S|,|P|,|Y|,E)$ are $(2137,4641,9890829,49961)$. All disjoint-mark triple records are injective on the stated tests.","open_gap_tex":"Individual finite checks only.","constants_exact":[],"scope_counterexample":"Overlapping controls collide.","next_target":"Audit the symbolic arguments separately.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-018","rev":1,"rows":[19],"bin":4,"wall":"O","title":"R6d · H1 without its cutoff","three_axis":"[counterexample | unchecked | finite_test]","status":"refuted","exec":true,"hypotheses_tex":"$A=C=\\{\\pm1,\\ldots,\\pm256\\},B=[512],n=2,N=512$.","statement_tex":"$|S|=1024, |P|=35336$, all degrees at least $1532>1024$.","open_gap_tex":"The printed threshold excludes this witness.","constants_exact":[],"scope_counterexample":"Strict product growth and sum failure both hold.","next_target":"Keep the tower assumption.","requires":[],"kills":[{"target":"Unthresholded H1","instance":"Signed interval at 512","keeps":"Balance, sum failure and strict product growth","drops":"Tower cutoff"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-019","rev":1,"rows":[19],"bin":4,"wall":"O","title":"P6 · Output overlap does not control spectral erasure","three_axis":"[counterexample | unchecked | instance]","status":"refuted","exec":false,"hypotheses_tex":"$A=\\{1,2\\}, B=\\{0\\}, C=\\{1\\}$ and the two off-diagonal singleton blocks.","statement_tex":"$K=1$ but second flattening rank drops from $2$ to $1$.","open_gap_tex":"The overlap-normalized observable bound survives.","constants_exact":[],"scope_counterexample":"Retained block label on all three legs.","next_target":"Use the third flattening to control outputs.","requires":[],"kills":[{"target":"Spectral erasure by K alone","instance":"Two singleton blocks","keeps":"Disjoint output labels","drops":"Equality of marked and unmarked second flattenings"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22-P6-020","rev":1,"rows":[21],"bin":4,"wall":"O","title":"P6 · Ratio magnitudes miss off-lines admissibility","three_axis":"[counterexample | unchecked | instance]","status":"refuted","exec":false,"hypotheses_tex":"$\\zeta$ a primitive cube root, $x=(1,1,1,1)$, $N=7$.","statement_tex":"The two vanishing coefficient lists $(1,1,2\\zeta,2\\zeta^2)$ and $(1,-1,2,-2)$ agree in all magnitudes. Only the latter has a cancelling pair.","open_gap_tex":"No height violation.","constants_exact":[],"scope_counterexample":"Fixed field and fixed point.","next_target":"Distinguish phases by residues.","requires":[],"kills":[{"target":"Off-lines recovered from magnitude records","instance":"Two cubic-root phase assignments","keeps":"All orders, all embedding moduli and total sum zero","drops":"Pairwise noncancellation in the second list"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22_triage_p6.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

### Completion record v2
The report digest below replaces only its own 64 hex digits with zeros before hashing UTF-8 including the final LF. The handback carries the literal digest. The verifier is embedded. No separate inbox.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] P6 T1–T3 give the complex rank and sharp charged ceilings. Under Row 19 sum failure R6a bounds long geometric cosets, and R6e gives half-retention for every independently valued box with N above (8sh)^(2h) and 8P_* at most X. [theorem | unchecked | universal] R6b–c give the restriction spectral maximum and the formal rectangular support function over each fixed field."
  open_assumptions: "Unrestricted H1, all residual clauses of 09, 19 and 21, and independent audits. Calibration uses [trusted_external_import | openai/math@0a7d702b | OAI.LinearAlgebra.SpectralBooks.square_exponent] and [trusted_external_import | openai/math@0a7d702b | OAI.LinearAlgebra.SpectralBooks.rectangular_exponent]. Euclidean comparison remains conditional."
  hunches: "P6 H1 above the tower. Replace box translations in R6e by a controlled distribution on normalized units."
  refuted: "P6 line 1028 strict count, H1 without the tower, universal two-copy and raw-energy tests, spectral erasure by output overlap, magnitude-only reconstruction and universal triangle interpolation. Positive total weight is necessary for the displayed quotient."
  do_not_redo: "If a proof uses only finite-field-compatible inputs, test nonzero constants. If promoting a slice, check every tower, zero case and strictness guard. Never multiply restriction differences without justification."
  gate_c_delta: "0/6 anchors, 0/41 files. Gate D also 0/6 anchors, 0/41 files. No kernel execution."
  research_leverage: "HIGH — a height-free product estimate for several valuation directions and a sharp separation of marked prices from output rank."
  audit_needed: "Carbon first on R6e unit translation and typical-set counting, R6a carries, R6b positivity and catalyst reuse, then P6 T3 overlap, T5 degrees and T8 boundary forms."
  next_attack: "At n=2 replace the box in R6e by a ratio set with small normalized translation cost and bound the fibers of the chosen orders."
  deliverables_sha256:
    report: "attacks/wave-22/astra63_w22_triage_p6.md ba787c87982ed35472b65784abe196dbbb3ae5abbaf84bae3a45c2974396e1f2"
    verifier: "inline Python cd4e20af9b9104d4a7738ffbb04bcd78e9c8fb35b964633673e0fd40c0180165"
    inbox: "none"
```

**EE Feedback** · The live override surfaced the earlier triangle and W-tensor warning, prompting a check of additivity.
The archive-filename query ranked unrelated rows ahead of the Row 19 guards. Exact file-to-row matching would help.
