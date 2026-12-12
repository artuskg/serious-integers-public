# Cyclotomic descent, a central order bound and the first loss of Euler separation

Wave 20 · Round 9 · 12 December 2026 · **Gate C 0/6**. [Corrections](ACTIVE_ERRATA.md) · [Round 8](astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md) · [Checker](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py).

**The 41959 ten has central order at most five.** Two explicit harmonic inequalities eliminate seven, including the branch with no further low atom. Exact integer models still realize one, three and five after adding all five Poisson translations. At length nine, changing unobserved prime classes reverses the weighted ordering even with all prime powers included.

For the escape theorem the new open endpoint is $.832078115333\ldots$ using the average Brun–Titchmarsh tables specified below. This is a modest improvement. The more substantial change in method is that interpolation need only work on the **actual** Fourier columns. A separate construction shows what the degree-ten bound loses at $4/5$. These are paper and interval arguments submitted for independent review.

## List B · LOAD-BEARING PROVED

### 1. One-colour cyclotomic interpolation [PROVED-FULL · class, with cited analytic inputs]

#### 1.1 Statement

Take a genuine irreducible even binary icosahedral doublet over $\mathbb Q$, allowing a fixed Dirichlet twist. Use the primitive raw Artin function $L$, conductor $N$, dual $L^\vee$, common gamma shift $e$ and root number $W$. For a pole $\lambda$ write $X_\lambda=1+|\Im\lambda|$,
$$J_\lambda=\sum_{k\ge1}\max(4,\log X_\lambda)^{k-1}|[L]_{\lambda,-k}|,\qquad
M_\pm(R)=\sum_{R\le\pm\Im\lambda<2R}J_\lambda^2.$$
Brackets are Laurent coefficients. Count each location once. Set
$$
B(u)=u\log(4/3)-(1-u)\log(1-u)-u\log u,\quad f=.565,
$$
$$
C_0=\frac{928556324390071}{7687008000000000}+\frac{14}{13}\log\frac{12-13f}{4.2}-B(4/7)+B(f),
\quad a_9=3-2.4\exp((C_0-.5)/8),\quad b_9=(9-a_9)/10.
$$

For a pole $\rho=\beta+i\tau$ with **$b_9<\beta<1$**, for every $\nu>0$ and on each end separately,
$$
\boxed{\limsup_{R\to\infty}R^{1-2\beta+\nu}M_\pm(R)=\infty,\qquad
\limsup_{\pm\Im\lambda\to\infty}X_\lambda^{1-\beta+\nu}J_\lambda=\infty.}\tag{1}
$$
Here $.83207811533<b_9<.83207811534$. The arithmetic uses ordinary prime predecessors only. The later trace-zero primes are chosen separately. Neither a joint splitting law nor the proposed Poisson–Dirichlet distribution is used.

#### 1.2 Exact input to the descent

Fix $j=\operatorname{ord}_{\rm pole,\rho}L$ and $c=[L]_{\rho,-j}$. The two inputs from [Round 8 §1.2](astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L28-L45) are as follows.

* Failure of either positive-end assertion gives, for all positive coprime $u,v$ prime to $N$,
$$
 A_v(u)=[v^{2s-1}L_{u/v}]_{\rho,-j}
 = [(-1)^e W N^{s-1/2}u^{2s-1} L^\vee_{-v/(Nu)}]_{\rho,-j}
 =B_u^{v\bmod N}(v).\tag{2}
$$
The subscript means multiplication by $\exp(-2\pi i n\alpha)$. In $B_u^t$ vary the argument modulo $u$ with the numerator fixed to $t$ modulo $N$. The multipliers are inside the germs. Indeed a saving $M_+(R)\ll R^{2\beta-1-\eta}$ follows also from a pointwise saving by the Brauer count. Reflection, Cauchy and the fixed rational Booker bracket then give regularity at $\rho$ as in [Round 4 §2.5](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L105-L115). The other end follows by conjugation.
* At prime moduli $q\asymp X$, on $B_q^t$ and on $A_{\ell q}$ with the argument fixed modulo a helper prime $\ell$ and varying modulo $q$, the total nonconstant Fourier support for a fixed finite list of charts is
$$\ll X^{\max(1/2+3d,10d)+o(1)},\qquad d=1-\beta.\tag{3}$$
The expansion uses fixed characters at fixed primes and moving primitive twists of the entire ten. This is a **sum over moduli**. The degree-ten smoothed split has length $X^5$. On a powered block of length $X^b$, $3/2\le b\le5$, the two large-sieve terms are $X^{2-(1-2d)b}$ and $X^{2db}$ up to arbitrarily small losses. The reflected side and transition cost $X^{10d+o(1)}$. The [sieve proof](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L39-L60) takes the reciprocal length exponent to zero after using fixed strict margins. No conversion from a first moment to a squared mass is used.

#### 1.3 What sampling rank actually suffices

Here is a useful strengthening of the descent criterion. Use $K=\mathbb Q(\mu_\infty)$, the union of cyclotomic fields. Suppose an unbounded sequence of blocks carries $\gg X/\log X$ ordinary primes $q$ each, and all the $B_q^t$ on these blocks take values in a **single finite-dimensional $K$-space** of complex numbers. This already contradicts (2) for $3/4<\beta<1$. In particular, any well-founded interpolation scheme down to finitely many rows, using matrices over $K$ having full rank on each actual support, suffices. Entries used for interpolation may also be arbitrary $K$-linear combinations of earlier values. This avoids both an auxiliary colouring and testing injectivity on unions of conjugate supports.

For the proof take simultaneous subsequential limits of counts in every fixed residue class divided by $X/\log X$, for primes at most $X$. The total mass is positive. A unit cell modulo $m$ has mass at most $1/\varphi(m)$ by the prime number theorem for fixed progressions. In any positive cell the primes $p\nmid mN$ missing some unit subclass have convergent reciprocal sum. Indeed, deleting one missing subclass at each of any finite selection keeps the mass unchanged and bounds it by
$\varphi(m)^{-1}\prod_p(1-1/(p-1))$ by CRT and the upper bound on the refined cells. Projective involutions have density $1/4$ and trace zero even after scalar twist. Inductively choose such a prime outside the exceptional sets of all current cells. The result is an infinite sequence with all unit cells of all finite squarefree subproducts $v$ represented by arbitrarily large sampling primes. This is the cell argument of [Round 8 §1.5](astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L77-L92).

Consequently every $A_v$ takes values in that space. Its mean on units is $c\prod_{p\mid v} z_p$, where
$$z_p=(a_p p^\rho-\Delta_p-p^{2\rho-1})/(p-1),\qquad a_p=0.$$
Indeed the local additive mean is $1$ on multiples of $p$ and $-1/(p-1)$ elsewhere. Dividing the averaged local series by the Euler series gives $(-1+pa_p p^{-s}-p\Delta_p p^{-2s})/(p-1)$. Multiplication by $p^{2s-1}$ before extraction gives the formula. [Exact CRT and recurrence checks](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L279-L312).

The $K$-span $E$ of the products themselves is finite dimensional, including $1$. Multiplication by any later $z_p$ preserves it since a basis involves just finitely many primes. Its multiplier ring is a finite extension of $K$, by injectivity of nonzero multiplication and evaluation at $1$. All later $p^{2\rho-1}$ therefore lie in $K F$ for one finite Galois number field $F$, obtained by taking a normal closure of finitely many algebraic generators. Determinants are roots of unity. The six exponentials theorem applied to $1,2\rho-1$ and the logarithms of three distinct later primes forces $2\rho-1=m/n\in\mathbb Q$ in lowest terms.

**The ramification argument changes here.** Every rational prime ramifies somewhere in $K$. Instead take $p\nmid n$ unramified in $F$. In $K F/\mathbb Q$ inertia at $p$ is central, as it restricts trivially on $F$ and the other coordinate is abelian. Bézout gives $p^{1/n}\in KF$. Thus the splitting field of $Z^n-p$ lies in $KF$. Its inertia at $p$ contains the full cyclic group multiplying the radical by $\zeta_n$, by Eisenstein over the unramified cyclotomic base. Inertia maps onto inertia in a Galois quotient, or one may work in a finite cyclotomic compositum containing this splitting field. Complex conjugation inverts the generator. Centrality requires $n\le2$, impossible for $1/2<m/n<1$. This proves the criterion. The denominator-two exception is real for this argument.

#### 1.4 Realizing the rank criterion

For any fixed $2/3<a<a_9$ the prime calculation in §1.5 gives $\gg X/\log X$ primes $q\in[c_0 X,X]$ with $q-1=rD$, $r>X^a$ prime. Choose $a$ so that $10d-1<a$, then $x<1$ close to 1 and
$$\max(0,10d-1,3d-1/2)<\theta<x-1+a,\qquad 3(1-a)<2x-1.$$

Use $X=2^i$, lower block $Y=2^{\lfloor xi\rfloor}$. Keep a most frequent class $w\bmod N$ per block. For each needed $t$ take a helper prime $\ell\equiv t/w\bmod N$ so that the next lower list has positive proportion in every unit class modulo $\ell$. This is available from a fixed finite family. For lower density at least $\delta$, take $J$ such primes with $\sum 1/(\ell-1)>\log(4/\delta)$. If all fail at threshold $\delta/(4J)$, removing a deficient cell for each leaves at least $3\delta/4$ in density but at most $\prod(1-1/(\ell-1))+o(1)<\delta/4+o(1)$. Here densities are relative to $Y/\log Y$. Choose these helpers before the sparse deletions.

Sample each chart of $A_{\ell q}$ at lower primes $p$ in its required cell, obtaining $B_p^t(\ell q)$. Sample $B_q^t$ at $\ell' p$ using the lower block's helper for $t$, obtaining $A_{\ell' p}(q)$. All upper rows of a given kind use a common sample. For a bounded bottom range keep all needed values. Filter upwards, retaining the previous lower lists. By (3) the number of rows with more than $X^\theta$ frequencies including the constant costs a power saving. For any of the required samples the fourth moment
$$M_q=\sum_{\chi\ne1}|\operatorname{avg}_n\chi(n)|^4$$
sums over the upper block to $\ll X^{2-2x+o(1)}$ by applying the multiplicative large sieve to the squared sum, since products of two sample integers have bounded multiplicity. Discard $M_q>X^{1-2x+\epsilon}$ for sufficiently small fixed $\epsilon$. The resulting power savings preserve every required positive lower density, uniformly by induction.

On each discrete-log fibre mod $D$ the relative count error is at most $D^{3/4}M_q^{1/4}=o(1)$. Each contains $\gg X^{x-1+a}/\log X$ distinct logs mod $r$ since the samples are distinct and below $q$. Prime Fourier minors on $C_r$ invert the grouped coefficients on the fibre, then inversion on $C_D$ gives the actual coefficients. For the minors one divides by the Vandermonde and reduces at $1-\zeta_r$, obtaining the nonzero quotient of exponent differences by index differences modulo $r$. This needs only that the **number of distinct projections of the support to the $r$-frequency coordinate** be at most the minimum fibre count. Total cardinality was just a sufficient bound. All matrix entries are cyclotomic, so §1.3 applies directly. This also identifies a weaker sufficient input for the next attack when the total is large.

#### 1.5 Ordinary primes and the numerical endpoint

Let $H_X(t)=\sum_{\sqrt X<p\le X^t}\pi(X;p,1)\log p$. We use $H_X(1)=(1/2+o(1))X$ by Bombieri–Vinogradov and the shifted log sum, as in Konyagin–Pomerance–Shparlinski, *On the Distribution of Pseudopowers*, arXiv 0712.1080, (7), (12). For almost-all-moduli Brun–Titchmarsh constants $C(u)$ one charges the interval by $\int C(u)\,du$. Specifically, sum on $X^u/2<p\le X^u$, normalize by $\log X/(X\log 2)$ and use $\sum\log p/(p-1)=\log2+o(1)$ there. The exceptional $O(X^u/\log^A X)$ moduli cost $o(1)$ by the trivial progression bound for large $A$. The ordinary Brun–Titchmarsh bound dominates uniformly away from 1. Integrate by reverse Fatou, counting each interior prime over length $\log 2/\log X$. The endpoint blocks are negligible.

**External input and its scope.** Use R. Li, *An average Brun–Titchmarsh theorem and shifted primes with a large prime factor*, arXiv 2508.18285v3, (4), §§6.2–6.11, PDF SHA-256 `8e892c0037cfe528cbf28c07db7a16ee1226087bf5d10d6886f9397339657003`. These are cited unconditional sieve estimates from a preprint. The abstract's infinitude alone would be insufficient. Equation (56) gives the strict charge $<.4993$ through $.679$. Continuing with the Fouvry envelope $8/(3-u)$ in Lemma 6 of the pseudopowers paper yields already
$$ b=(9-(3-2.321\exp(-.0007/8)))/10=.832079692138\ldots.$$

The [independent outer integration](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L313-L392) uses the more detailed table inputs. Use $1+150(u-.5)^2$ through $.51$. Then use the upper endpoint steps in Li's cases 2–5 and 8–10 through $.565$, taking suffix minima by monotonicity and incorporating the Harman points from Lemma 6. On $[11/21,17/32]$ take the smaller of each applicable step and $1.725+13.125(u-.523)$, Li (38), (41). Use that affine endpoint at $11/21$ to cover the preceding short gap. All 138 rational endpoints and values are embedded. This gives the rational part of $C_0$. Continue with $14/(12-13u)$ less $\log(4(1-u)/(3u))$ up to $4/7$ and without the subtraction to $.6$. This reads the ranges directly from the formulas, avoiding the inconsistent equation numbering in the transition prose of §6.10.

Thus $C_0=.23148076539058\ldots$, the combined charge through $.679$ is $.49924564588338\ldots$, and
$$\limsup H_X(a)/X\le C_0+8\log(2.4/(3-a))<.5\qquad (.6<a<a_9).$$
There is at most one prime factor above $\sqrt X$ in a predecessor. Its log costs at most $\log X$. The strict deficit gives the required positive proportion, even after dropping primes below a sufficiently small fixed $c_0 X$. The checker evaluates the stated table entries as upper bounds, without redoing Li's underlying multidimensional quadratures. The published-only fallback remains [Round 8 §1.3](astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L46-L60), $.832299252823\ldots$. The new table digits have the external dependency just identified.


### 2. A simultaneous endpoint countermodel [PROVED-FULL · information retained by (2), (3) and means]

There are two distinct bottlenecks. On a single cyclic group $C_{rD}$ with $r$ prime, $(r,D)=1$, omit just one log class modulo $r$, in **every** $D$-fibre. The mask has normalized nonprincipal fourth moment $(r-1)^{-3}$. Yet the missing indicator has $r$ Fourier columns, is rational-valued and has nonzero mean. Thus even identifiability of the mean can fail at $r$ columns on $r-1$ samples per fibre. This is exact by prime minors. At $q=83,r=41$ the [rank check](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L442-L472) is $40$ before and $41$ after restoring one cell. No avoidance claim about actual prime samples follows from this mask.

A stronger obstruction holds at $d=1/5$ even on **actual integer arguments**. At this exponent (3) permits the entire character group at every modulus. The following construction realizes (2) with **arbitrary prescribed means for all $A_v$ simultaneously**, including the exact squarefree products, and arbitrary means for every $B_u^t$ with $u\ge3$, $(u,N)=1$, $t$ a unit mod $N$. It works for any $N\ge300$. The small-level cutoff here is just a convenient sufficient constant.

For each positive primitive pair $(u,v)$ reduce $u$ to its least positive representative modulo $v$ whenever $u>v$, and reduce $v$ modulo $Nu$ whenever $v>Nu$. At most one move applies, each decreases the sum, and the terminal pair satisfies $u\le v\le Nu$. The terminal pair is invariant under $u\mapsto u+v$ and $v\mapsto v+Nu$. Assign one scalar to each terminal pair. Reading it from either side gives both periods and (2), including all CRT charts. Now order equations by key $v$ for $A_v$ and $2u$ for $B_u^t$, breaking ties in favour of $A$.

* At $A_v$ the terminal pair $(v-1,v)$ for $v\ge2$ is unused by earlier $A$ rows since the second coordinate cannot increase. It is also unused by earlier $B$ rows since $v-1\ge v/2$. Use $(1,1)$ at $v=1$.
* At $B_u^t$ choose $2u<v<Nu$ in class $t$ coprime to $u$. This terminal pair cannot occur in earlier $A$ rows or at a smaller $u$. At the same $u$ a different chart cannot reach it since decreasing the first coordinate is irreversible. To see existence, the $u$ representatives give $\varphi(u)$ coprime entries. For $3\le u<144$ at most one representative is too small. Otherwise inclusion-exclusion on the first short interval excludes at most $2\varphi(u)/N+2^{\omega(u)}$. Here $\varphi(u)/2^{\omega(u)}\ge\sqrt u/6$ by multiplying the prime-power inequalities, with losses only at $2,3,5$. The lower bound is at least 2.

At each equation freeze all previously unused cells it sees at zero except the distinguished one. Adjust that one by the deficit of the prescribed row sum divided by its occurrence count. No earlier sum changes. This triangular construction also works for vectors of formal coefficients. [Exact run](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L393-L441) at $N=307$ checks 4,625 sums and the period moves.

Thus a support envelope allowing full rows, periodic reciprocity and even both families of principal means do not force a contradiction. This is a logical barrier at $\beta=.8$ for **these data**. It leaves out nonprincipal Euler identities linking composite twists, analytic size controls, and the actual common zeros. It is not a model of an Artin function. With the present predecessor input the earlier sufficient condition is $10d-1<a_9$. Even ideal predecessor exponents could only approach $10d-1=1$ by that argument.

### 3. The integer gate at 41959 [EXACT-COMPUTED + proof · instance]

#### 3.1 System and data

Put $P=41959$, $z=s-1/2$. Use additive character notation $G=4_s+6_s$, $H=6_s$, $U=G+a$, $V=G+b$, $Q_s=H+a+b$. The completed ten $F$ and six $V_6$ are odd, with virtual quotient $\sqrt P\,V_6^2/F$. The [six census](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L9-L65) gives a simple centre and no other real six zeros, and excludes $|\Re z|\ge.06$ through height four. A real virtual pole forces an off-axis quartet $x=|\Re z|>.08$, $0<y=|\Im z|<2$. Retain the actual six divisor. For the five entire factors require reflection in both axes, nonnegative integer multiplicity, the correct central parities and
$$u+v+h=q_s+2g$$
pointwise for their orders. Write $A_0=U-G$, $B_0=V-G$ for signed differences of divisors.

Use the [Round 7 explicit formulas](astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate.md#L114-L139) and [Round 8 system](astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L102-L116). Count the full orbit mass against
$$h_j(z)=\Re\left[\left(\frac{\sinh(z/4)}{z/4}\right)^8\cosh(jz/2)\right],\quad
 K_{c,t}(z)=\tfrac12\Re\left(\frac{w}{w^2-z^2}+\frac{\bar w}{\bar w^2-z^2}\right),\quad w=c+it.$$
For $G$ use $0\le j\le38$ and $22<\sum K_{1.5,0}<33$. For $A_0,B_0$ use $0\le j\le24$. For all three require all ten Poisson sums at $c=2.5$, $t=0,2,4,6,8,10,12,16,20,25$, and now **all five** at $c=1.5$, $t=7,8,9,10,11$. By addition these enforce the corresponding shorter observations on $U,V,Q_s$. Matching all five new values includes $K_{1.5,9}$ and every adjacent difference. Indeed the leading $-c\Re z^{-2}$ cancels, leaving $O(|y|^{-4})$ in each difference.

[Old rows](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L23-L217) use the 42 authenticated half bins through $e^{21}$ for $G$ and 2,484 nonzero corrections, including ramification. The other rows use support 14 and the old $c=2.5$ prime-power cutoff two million. The 86-million **prime** ledger alone does not give the 39 moments.

[New rows](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L531-L580) use $(D,f)=(10,3),(2,1),(2,1)$ for degree and half conductor exponent of $G,A_0,B_0$. At $c=1.5$ they are
$$f\log P+\frac D2\Re(\psi(1.5+it/2)-\log\pi)
-\sum_{p^k\le M} b(p^k)\log p\,\cos(kt\log p)/p^{2k}\quad\pm\quad 1.224D/M,\qquad M=86\,000\,000.$$
Here $b$ denotes power traces. At $P$ the four traces for $G,H,a,b$ are $(4,2,0,0)(-1)^k$. At good primes use determinant one and the spin character polynomials. Partial summation of $\Lambda(m)m^{-2}$ uses $\psi_{\rm Ch}(M)>.99M$ from prime logs alone and $\psi_{\rm Ch}(x)\le1.107x$ beyond $M$, giving $2(1.107)-.99=1.224$. The elementary proof and implementation are those of [Round 8 §4.2](astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L185-L213). Each displayed value below has error below $7\cdot10^{-7}$ including rounding.

|row|7|8|9|10|11|
|---|---:|---:|---:|---:|---:|
|$G$|32.662654|33.372305|33.941913|34.368849|34.686748|
|$A_0$|10.737166|11.001417|11.074724|11.120260|11.379626|
|$B_0$|10.752089|10.508235|10.648846|10.988632|11.258635|

The certificate solves the equalities for every vector of observations inside the computed balls. It therefore covers the true correlated differences without assuming independent errors or choosing preferred values inside the balls.

#### 3.2 Central order seven is impossible, including an empty window

The new bound uses only the 39 moments, integer symmetry and the old budget. Write $K=K_{1.5,0}$. The two [integer coefficient vectors and interval proof](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L648-L779) define
$$D_i=\sum_{j=0}^{38} c_{ij}h_j+u_iK,\qquad i=0,1.$$
Divide each entry of `DUALS` by $10^{13}$, the last entry being $u_i$. These are $.0035,.025$. Suppose $g\ge7$ and remove exactly seven central atoms. The upper bounds on the remaining sums are
$$
\sum_j c_{ij}(\sum_G h_j-7)+u_i(33-14/3)
\quad<\quad .943,\;-.954
$$
respectively. The actual interval upper endpoints are approximately $.942328752004$ and $-.954732186701$.

1. $D_0$ is nonnegative on the strip. For $|y|\le .45$ it exceeds $1/4$, and on either axis there it exceeds $1/2$. A noncentral quartet or pair in this box would therefore cost more than one. Any extra central mass is even and also costs more than one. Consequently there is **no remaining atom** in the closed box.
2. $D_1$ is nonnegative throughout $|y|\ge .45$ on the strip. The remaining sum cannot be negative. This contradicts the second upper bound even on the branch where the low box is empty.

For the continuous bounds, put $L_i=3,36$. The weighted absolute coefficient sums $\sum_j |c_{ij}|\cosh(j/4)$ are below $L_i$. At $|y|\ge30$ the spline part costs at most $2L_i(4/|y|)^8$, below $u_i/(4+y^2)$ by the check at 30 and monotonicity of the ratio. The two simple fractions give $K\ge1/(4+y^2)$. On the remaining rectangles use harmonic minimum principles and reflection. For the low rectangle test all four edges for $D_0$, with the stronger thresholds on the axes. Above $.45$ test the bottom and the outer vertical edges of the full strip, using even symmetry.

Linear interpolation of an edge segment of length $\ell$ costs at most $B\ell^2/8$. Up to height ten the second derivative bound is $L_i21^2\cosh(1/8)^8+2u_i$ by the exponential transform of support $[-21,21]$. Beyond ten use Cauchy at radius $.1$, giving $200L_i e^{1.9}(4\cosh(.15)/9.9)^8+2u_i$. The rational second derivatives use $|1.5\pm z|\ge1$ on the evaluation edges. Adaptive interval subdivision certified 17,828 and 22,317 segments. Hence **$g\in\{1,3,5\}$ unconditionally**. A central pole of the virtual quotient has order at most three.

#### 3.3 Certified surviving spectra

Here are **all** nonreal positive-height $G$ orbits through 2, coordinates within $.00003$. Each $(x,y)$ represents the four unit masses $\pm x\pm iy$, and each listed axis height represents the pair $\pm iy$. Beyond the stated real pair there are no extra real zeros in these models.

|$g$|real pair|quartets|axis heights|
|---:|---|---|---|
|1|$\pm.04$|$(.12194,.33597),(.07030,.67217),(.19048,.98554),(.21170,1.23850),(.19037,1.47959)$|$1.72285,1.77454,1.90559$|
|3|none|$(.11596,.33625),(.05335,.67291),(.18537,.98640),(.20669,1.23854),(.18574,1.47827)$|$1.71440,1.76988,1.91866$|
|5|none|$(.26594,.42281),(.34393,.75419),(.41333,1.03850),(.45049,1.30524),(.46379,1.57269),(.46834,1.84923)$|none|

All three have no $G$ atom in $.45\le y\le.66$. With $g=1$ the real pair forces virtual poles. With $g=3,5$ the centre forces a pole of order one or three. At every indicated escape quartet the actual $H$ order vanishes. Take the two signed companion spectra with central charge $+1$ each and unit noncentral atoms, and set
$$\mu_U=\mu_G+A_0,\qquad \mu_V=\mu_G+B_0,\qquad \mu_{Q_s}=\mu_H+A_0+B_0.$$
This realizes $(u,v,h,q_s)=(g+1,g+1,1,3)$ centrally. Replacing either one companion centre by charge $-1$ and a unit pair $\pm10^{-16}i$, then solving again, realizes $(g-1,g+1,1,1)$ or its interchange. Thus even the minimum $u+v=2g$ survives. These choices obey positivity and the order equation at every point, including any coincidences. They assert existence in the specified system, without claiming that these are all solutions or are Artin divisors.


#### 3.4 Existence with integral tails

All centres and orbit seeds below 48 are [embedded as decimals](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L782-L2785). Above $L=48$ use **one simple pair at each inverse quantile** for each of $G,A_0,B_0$. Put
$$
 a=D/(2\pi),\quad b=(f\log P-\tfrac D2\log(2\pi))/\pi,\quad
 r(y)=a\log y+b,\quad R(y)=y(r(y)-a),
$$
$$y_k=R^{-1}(R(L)+k+1/2),\qquad k=0,1,\ldots.$$
Here $a,b$ are density parameters. Thus the positive count through $T$ has main term $R(T)$ with bounded discrepancy, and no fractional residual or unpopulated long gap is used.

[Infinite sums](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L581-L646). For splines evaluate the first $\lfloor R(1100)-R(L)\rfloor$ pairs. Each Newton proposal $x>L$ has checked residual below $10^{-35}$ and $R'>3$, hence the root lies within $10^{-35}$. For the rest the count discrepancy and monotonicity bound the error by
$$2\cdot4^8\left(\frac{r(1000)+a/7}{7\cdot1000^7}+\frac2{1000^8}\right)<5\cdot10^{-16}.$$

For a Poisson pair put $g(u)=w/(w^2+y(u)^2)$ with $R(y(u))=R(L)+u$. Use twice the real part of midpoint Euler–Maclaurin. The integral equals
$$
\sum_{k\ge0}(-1)^k(w/L)^{2k+1}
\left(\frac{r(L)}{2k+1}+\frac{a}{(2k+1)^2}\right).
$$
Keep 65 terms and bound the rest by $(26/48)^{131}(r(L)+a)/(1-(26/48)^2)$. Subtract $\sum_{k=1,3,\ldots,11} (2^{-k}-1)B_{k+1}g^{(k)}(0)/(k+1)!$, using the operator $r(y)^{-1}\partial_y$ on convergent local series.

For the remainder, on $|\zeta-y|=y/3$ the error of the linearization of $R$ is at most $ay\log(3/2)/3<yr(y)/12$. Rouché gives an analytic inverse for increments of modulus below $yr(y)/4$ since $r(y)>3$ and the logarithm is analytic on the disk. There $|g|\le200/y^2$ by $|w|<26$ and $|\zeta|\ge2y/3$. Cauchy, $du=r(y)dy$ and the periodic Bernoulli bound give error at most
$$
\frac4{(2\pi)^{12}}\frac{200\cdot12!\cdot4^{12}}{13\,r(L)^{11}L^{13}}.
$$
Together with the series tail this is below $10^{-19}$ before taking twice the real part.

[Existence test](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L2786-L2906). Freeze the centre, specified real and tiny imaginary pairs and all seeds above 35. Vary each remaining positive ordinate and each strictly positive abscissa. Let $S$ be the vector of 54 or 40 observations, $J=S'(0)$, $B=J^\top(JJ^\top)^{-1}$, $o$ the target after tail subtraction. The interval inverse exists. For $\delta=o-S(0)$ choose upward radii $r_i=2|(B\delta)_i|_{\rm upper}+10^{-10}$. The variables are displacements about exact decimal seeds.

For each mass $k$ and complex column $C(z)$ of tests before real parts, bound component $i$ of the preconditioned nonlinear remainder by
$$
\frac{k}{2}(r_x^2+r_y^2)
\left(|(B\Re C'')_i|_{\rm upper}+|(B\Im C'')_i|_{\rm upper}\right)
$$
on its full box, summing over orbits. This follows by integrating the second derivative on the segment, with $r_x=0$ on the axis. Multiplication by $B$ precedes absolute values. The maximum ratio to $r_i$ is below $.073$, so
$$
u\mapsto B\{\delta-(S(u)-S(0)-Ju)\}
$$
preserves the box. Brouwer and $JB=I$ give an exact solution. The margins below are outward bounds, also covering both companion re-centering trials.

|measure|seed orbits below 48|variables|maximum radius below|maximum remainder ratio below|
|---|---:|---:|---:|---:|
|$G$, 1|551|395|$.0000101$|$.0011$|
|$G$, 3|551|395|$.0000104$|$.0014$|
|$G$, 5|537|394|$.0000154$|$.0091$|
|$A_0$|173|126|$.0000280$|$.0727$|
|$B_0$|178|126|$.0000439$|$.0014$|

#### 3.5 Sliding local counts

For each actual entire spin factor of degree $D$ and conductor $P^{2f}$ impose, for **every real $T$**, the necessary count bound
$$
\#\{|\Im z-T|\le1\}\le
C_{D,f}(|T|)=\frac52\left[f\log P+.6D+
\frac D2\left(\log\frac{3+|T|}{2\pi}+1\right)\right].
$$
At $1.5+iT$ in centred coordinates each atom counted contributes at least $2/5$ to the real log derivative, by $1\le1.5-\Re z\le2$. All other terms are positive. The Euler cost is at most $-D\zeta'(2)/\zeta(2)<.6D$ (for example sum $\log n/n^2$ through 1000, integrate the upper tail and divide by the lower partial zeta sum). Comparing the digamma limit sum with the integral gives $\Re\psi(v)\le\log|v|+1/\Re v$ for $\Re v>0$ by integrating the absolute derivative of $(v+t)^{-1}$. This proves the bound at $v=1.5+iT/2$.

[Window sweep](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L2907-L2967). For $0\le T\le49$ enlarge every possible occupancy interval by the coordinate box and outward endpoint padding. Include all tail ordinates needed through 50. Test at every entry event with ties counting the entering atom first. The cap increases between events. For the variant with a negative central charge count two extra positive atoms at zero with padding larger than $10^{-16}$. This upper bounds both shifted atoms even at endpoints. The largest counts are at most 27 for $G$ and 10 for either companion. Slack exceeds 83 and 21 respectively. Beyond 49 the quantile count is at most $2r(T+1)+1$, below the cap at 49 and growing more slowly by differentiation. The cap adds in $(D,f)$, so the bounds for $G$, companions and actual $H$ imply them for $U,V,Q_s$. For the old $K_{1.5,0}$ budget, the pairs past 48 add at most $3((r(48)+a)/48+1/48^2)$ by integral comparison. The finite and infinite parts together are strictly between 22 and 33.

#### 3.6 The rank-four pole

The [independent rank-four result](astra63_w20_r5_big2_turn2_cstar_norm_and_descent_audit.md#L227-L266) gives a pole below height 15 and a weighted residue above $24/7006$ in modulus. The character is
$$\Theta=(6_s-4_s)^{\otimes2}=2\cdot1+3_a+3_b-4_e.$$
[Exact trace check](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L473-L503) in $\mathbb Z[\varphi]$ uses $(\psi^5 a)^2=a^2+b^2-ab$ on all nine classes. Inertia of order three gives invariant dimension $(4+1+1)/3=2$. A pole requires $\operatorname{ord} L(4_e)>2\operatorname{ord}\zeta+\operatorname{ord}(L(3_a)L(3_b))$ there. These are ordinary coordinates. The spin order cone has disjoint coordinates by [the induction table](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L175-L221). At one point setting just the ordinary $4_e$ order to one is already compatible with nonnegative ordinary columns. More generally keep all **actual** ordinary data unchanged alongside any displayed spin model. This preserves the cited ordinary residue assertion in this relaxation. Tensoring characters is not multiplication of their Artin functions. No pole location, order or residue of the spin quotient follows from this datum alone.

### 4. Weighted (IV) and the first ambiguous length [EXACT-COMPUTED · fixed prefix]

Return to the disk variable $z$, $s=2+3z/(1-z)$ and damping $(1-z)^{10}$. Use the [undivided system](astra63_breakthrough_blueprint_v1_review.md#L186-L216) in the [Round 8 normalization](astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L165-L219). In function notation the two denominator blocks for target $a$ are $G,VH$, the numerators $U,Q_sG$. Swap $U,V$ for $b$. Let $T$ stack the lower triangular sections of the damped denominators, and $\Pi$ project onto the right singular vectors with $\sigma\le n^{-1/3}$. For the split vector $b_{<n}$ of $\Gamma((s+1)/2)^2L_{\rm target}-B_{\rm bulk}$ the exact formal identity $Y=T b_{<n}$ gives
$$E_n=\frac1n\sum_{\sigma_i\le n^{-1/3}}|\langle Y,u_i\rangle/\sigma_i|^2
=\|\Pi b_{<n}\|^2/n.$$
It holds at the expansion point even for the modified Euler products below. No pole removal inside the disk is required.

[Recomputed bounds](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L2968-L3211) for the genuine stacks, valid for **every** continuation by good classes with the authenticated prime prefix through $M$, are

|length|small count each|$E_n(a)$|$E_n(b)$|
|---:|---:|---|---|
|5|2|$(.023,.030)$|$(.219,.300)$|
|6|2|$(.027,.037)$|$(.378,.532)$|
|7|3|$(.009,.026)$|$(.363,.724)$|
|8|3|$(.00027,.024)$|$(.027,.561)$|

The proof uses the positive omitted-log envelope of Round 8 §4.2, exponential convolution, subspace min-max and the single-vector lower bound at eight. For clarity, at $t=\log M$ take $p_0=1$, $p_j(u)=\sum_{\ell=1}^j(-1)^{j+\ell}\binom{j-1}{\ell-1}(3u)^\ell/\ell!$ and $b_i=[v^i]p_j(t+v)$. Positivity of $b_i$ and the shifted coefficients of $2p_j-p'_j$ gives decreasing absolute weights after $M$. The log error at degree 18 is at most $18(.117 b_0+1.107\sum i!b_i)/(Mt)$ by partial summation. Scale down by nine for a doublet. The split bulk uses 48 terms and 144 Legendre nodes on $[0,4]$, with absolute errors below $10^{-14}$ through index **eight**. In the cited ellipse argument the Cauchy factor is now 256. The checker verifies the doubled bounds in [the constants test](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L504-L519).

#### 4.1 Opposite strict orderings at length nine

Keep every prime through $M$. At all primes $M<p\le M^3$ choose one common class in the table below. Above $M^3$ **any** good classes are allowed, including the true ones. At each prime all factors and both orientations share the chosen class, and all prime powers follow its actual recurrence. Thus even finitely supported modifications of the genuine Euler product suffice. These are test continuations of the prefix, with no assertion of a new global Galois realization.

|class on that range, first traces $(a,b)$|small count each|$E_9(a)$|$E_9(b)$|
|---|---:|---|---|
|order four $(0,0)$|3|$(.0007,.0009)$|$(.068,.070)$|
|order three $(-1,-1)$|3|$(.0166,.0170)$|$(.0092,.0095)$|
|order ten $(\varphi,1-\varphi)$|3|$(.0323,.0328)$|$(.0123,.0128)$|

So **nine is the first length after five where intervals valid over this entire prefix class must overlap**. More strongly, one shared Euler continuation reverses the ordering. No equality between two specific discrete scores is needed for this claim.

#### 4.2 Tails and projectors for that certificate

[New Euler calculation](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L3212-L3358). First powers past $M$ use the jet of $\sum_{k=1}^{79}\mu(k)\log\zeta(ks)/k$ minus the primes through $M$, including $P$. On $|z|=1/4$ one has $\Re s\ge1.4$, so the omitted series costs at most $3\cdot 2^{-80}$ before a coefficient factor of $4^8$. The index-eight prime jet is $.672693171734769$ within $10^{-14}$. Counting only new primes would miss, for example, the nonzero doublet log contribution of size above $10^{-5}$ from higher powers between $M$ and $M^2$. Compute all those terms separately. Their base primes are known.

Set $J(y)=\sum_{h=1}^8\binom7{h-1}(3y)^h/h!$, majorizing each absolute coefficient polynomial through index eight on the ranges used. For powers above $M^2$, a block $(X,2X]$ contains at most $\sqrt{2X}\log(2X)/\log2$ prime powers with exponent at least two. With $y=\log(2M^2)$, the first error bound per unit degree is $\sqrt2\,y J(y)/(M^3\log2)$ and successive ratios are at most $2^{-3/2}(1+\log(2)/y)^9<.42$. The sum is below $2\cdot10^{-10}$. First-prime overrides above $M^3$ add at most $2J(t)t/(M^3(t-8))$ for $t=3\log M$ by integration over all integers, since $J(t+v)\le J(t)e^{8v/t}$. Combined error is below $2.8\cdot10^{-10}$ per degree, plus the prime-zeta truncation. The exponentials, bulk subtraction and denominator sections use interval arithmetic throughout.

Floating SVD only proposes bases. For three low columns $V$, the corresponding left columns $U$ and diagonal proposal $D$, interval leading minors prove $V^\top V>.999999 I$ and $\|Tv\|<.07\|v\|$ on their range. Six independent high columns prove $\|Tv\|>.55\|v\|$ there. Thus exactly three qualify. Put $P_0=V(V^\top V)^{-1}V^\top$. The checked angle bound is
$$
\|\Pi-P_0\|\le \frac{1.000001}{.48}
  \big(\|TV-UD\|_F+\|T^\top U-VD\|_F\big).
$$
Project the two residuals on a true high singular pair. Each two-by-two system has least singular value at least $.55-.07=.48$. Sum in squares, divide by the lower singular bound for $V$, and use equal ranks. Enlarge the Gram-computed norm $\|P_0 b\|$ by this angle times $\|b\|$ before squaring. [The assertions](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L3393-L3404) bind both orientations.

### 5. Replay and controls

Run `python -Bu CHECKER prime_traces.csv CLASS_SHARD_DIRECTORY moments10.txt --selftest` with NumPy, SciPy and python-flint. Assertions must be enabled. [Input checks](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L51-L81) and [shard reconstruction](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L218-L248) bind the two-million prime table `beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b`, concatenated shards `65089972d4415a0eef5ae7e1d0ecd447caa13758170b3338e50bd6e21c327547` and 42-bin receipt `aad78c63bd2404b647ba891bf9f954253256385b1bc055dd39dff32207c8ac2e`. The prime sieve checks all 4,998,469 good primes through $M$, last 85,999,937. This reuses the earlier arithmetic authentication of Frobenius classes and fixed-point bins.

The standalone verifier imports no project modules. The full run with nice increment 10 and two-thread caps exited **0**, with **78/78 negative controls rejected**. [Mutation suite](../checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py#L3405-L3567) includes exponent endpoints, missing-cell ranks, periods, altered inputs, representation signs, corrupted dual rows, wrong central charges, moved or removed orbits, window clusters, swapped embeddings, Poisson signs, jet tails and projector errors. The executable checks finite calculations. It does not verify the general large-sieve argument, the external sieve tables, six exponentials or the existence theorem used for a continuous self-map.

## List A · CONDITIONAL / PARTIAL / NUMERIC

* **Escape.** The new numerical endpoint uses the cited preprint tables as mathematical inputs. Independent checking of the underlying sieve regions and their quadrature would remove reliance on those tables. Neither $.82$ nor $.8$ is attained. For any $\beta>.8$ the proof would work with the ordinary large-factor marginal at all fixed exponents less than one. This observation is conditional. The full distribution asserted by the preprint discussed in [Round 7 §2.6](astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate.md#L100-L109) has not been established here. A distinct sufficient input is full sampling rank just on the actual columns through a positive-proportion recursion.
* **Real-pole gate.** Open for $g=1,3,5$. One needs a further analytic restriction incompatible with all relevant integer spectra. The certified models include sliding local bounds and the leading count, but impose only the specified equalities. They need not satisfy other logarithmic derivative values or arise from completed functions.
* **Weighted limit.** The true $E_9$ ordering and the limit in (IV) remain open. The tail construction uses genuine class rules prime by prime. A new estimate on the actual weighted class sums beyond the ledger, or a relation among them coming from the fixed extension, is required for a sharper conclusion about this packet.

## HUNCHES & UNEXPLORED BRIDGES

**HUNCH.** The successful order-seven exclusion uses a cost for the *first whole orbit* followed by an independent test on its complement. For five, optimize that pair of tests jointly over the first quartet box and its reflected successor. The present witness rules out success with the same observations alone. A shorter-scale new test, for example a translated difference near the first positive ordinate, may be more informative than additional far translations.

## FAILED / REFUTED / NEGATIVE REGISTER

* **BARRIER.** At $\beta=.8$ the degree-ten support bound allows full rows. The simultaneous construction in §2 defeats inference from periods, principal means and that count alone. Full nonprincipal Euler compatibility is outside the construction.
* **REFUTED in the enlarged integer system.** Excluding three old boxes at shift 9 did not exclude their branches. New solutions pass all five shifts, the inherited equalities and the local bounds. The seven branch is genuinely eliminated.
* **REFUTED for prefix-only certification.** The length-eight strict ordering does not extend uniformly to length nine, even with shared conjugacy classes and all powers restored. No reversal of the genuine scores is asserted.

## DO-NOT-REDO & KILL CRITERIA

* If a proposed descent retains only periods, means and full support, test it against the terminal-pair construction before estimating constants.
* If a proposed real-pole test is a linear combination of the retained rows, retire it. It holds identically on the new exact witnesses. Add genuinely new observations before further subdivision.
* If an Euler estimate uses only the prime prefix and unrestricted good classes afterwards, it cannot prove disjoint bands at nine. Test it on the order-three continuation.

**Gate C 0/6.** No universal anchor changed. For the two Markdown digests replace the last 64 hex characters on both the `report` and `inbox` digest lines by zeros before hashing each LF UTF-8 file. The verifier digest is literal. Literal hashes of all three files accompany handback.

```yaml
completion_record:
  proved: "Both one-sided escapes for b9 < beta < 1 with b9 = .832078115333... from Li's tables. The 41959 ten has central order 1, 3 or 5. Each survives the enlarged integer test. The first loss of uniform weighted separation after length five occurs at nine."
  open_assumptions: "The preprint sieve quadratures need independent review. The .82 target, real-pole exclusion and genuine weighted limit remain open."
  hunches: "A new translation near the first quartet may combine with complementary orbit tests."
  refuted: "Five new translations and the stated local counts fail to exclude all integer models. The prime prefix permits opposite orderings at nine. Full Fourier support permits reciprocal periods with arbitrary principal means in the stated range."
  do_not_redo: "Skip linear combinations of retained observations. Test prefix-only bounds against the order-three continuation."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — central order seven is excluded and exact counterexamples identify two limits of the current data."
  audit_needed: "Review the prime tables and inertia argument, terminal-pair model, harmonic duals, infinite tails, interval boxes and singular projectors."
  next_attack: "Add an independent low-height Poisson difference and test the first quartet and its complement for central order five."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md bff0674c4ecb23ac314947829f47e94a402d64c95a134d15de0f318b1c7953a3"
    verifier: "attacks/checks/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate_check.py 2242fef11971b2128d8bf01685a590faf129021bdbbc37122799512ab206e97d"
    inbox: "wiki/inbox/20261212-221600_astra63-w20_r9-cyclotomic-41959-k159_f914.md 2cf4c7a16365ddfaf8b6e77045cd5f3e57b33d3ab57f5f863c7f9eadea235912"
```
