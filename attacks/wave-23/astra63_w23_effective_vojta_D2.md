# Row 25 · Effective bounded-degree reconstruction of (D), second row

**Result.** The field comparison holds with coefficient **one** for either contact in the frozen interface, with no loss for common exclusions. Under the solver and the geometric inputs specified below, for each fixed degree bound one can prescribe **any fixed additive saving** on the surviving open of each positive-dimensional piece. Only finitely many individual moduli points then require a price. There is an exact formula for the least nonnegative additive constant on the larger principally polarized problem. The actual arithmetic moduli data remain an input. No solver was extracted or run, and no numerical bound on its cuts or on the resulting maximum is claimed.

**Evidence.** Base `519e085614c0e728bd1a360860ed3ba0fe4126b1`. Paper, `exec: false`, one lineage, `[unchecked]` throughout. Subscription only, `$0` Bedrock. No Lean build or kernel result here. Gate C and D unchanged. All heights and logs below are absolute logarithmic heights and natural logs.

* [Archive L](../../statements_only/statements_only/LangSilvermanConjecture.lean#L304-L379), SHA-256 `2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1`, matches the unextracted TAR member. [Representative test](../persistent/astra63_programm_a_wall3/CP-W3-036.md#L8-L21) and [(5)](../persistent/astra63_programm_a_wall3/CP-W3-036.md#L97-L104) specify a proposed route only.
* [Question D](astra63_w23_w3_projected_counting_p_and_price5.md#L103-L139), SHA-256 `17354759019deaee00e4f64a2bb6e3f377d3630a53c0820036723d4e588bde53`. [U2 and G1–G4](fable52_w23_w3_a2_price5_finiteness_3rd_fam_audit.md#L57-L78), supplied working file SHA-256 `4830bb66064d95d63d19a47cc60a3c60b65c966b89c04648903c855fee475624`, identify questions. Live [errata](../wave-20/ACTIVE_ERRATA.md#L428-L432) consulted including the [cut-size caution](../wave-20/ACTIVE_ERRATA.md#L195) (snapshot SHA-256 `ccab3b58037faa619515effc05bf932cf5d63642216ccabb6d78859981e5010e`). No verdict or assertion of (D) is a premise.
* *EV* *(pinned Tier-1 external import)*, SHA-256 `f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e`, *manifest* *(pinned Tier-1 external import)* and *theorem map* *(pinned Tier-1 external import)*. Use `[trusted_external_import]` at `openai/math@0a7d702b`, namespace `OAI.NumberTheory.EffectiveVojta.Solvers`, theorems `coverage`, `solve_correct` and `prescribed_correct` as statements only. EV:1035–1054 has `sorry` in this comparator. No inference from compiling it, or from a different Vojta theorem.

## 1. LOAD-BEARING PROVED

### 1.1 Target and precise implication

L:304–342,352–379 ranges over **every** number field ground $F\subset\overline{\mathbb Q}$, $D=[F:\mathbb Q]$, every abelian variety $A/F$ of dimension $g$, every $m$ and archive embedding $c$. Write $q=c.\mathrm{canon}$ and $B_*=(2D)^{\operatorname{ack}(32,g)}$. For $g>0$ a generating singleton needs Below and Over at $B_*q(P)$, a generating real sublevel needs Over at $B_*t$, and every independent generating list of length $r$ needs Over at $(B_*r)^r\mathrm{reg}$ with the half-pairing. Generation uses the ground endomorphism module and the fixed nonzero multiple in L:319–323. In all dimensions HeightGap needs $1\le B_*q(P)$ off finite order and the count $\le B_*(\lfloor\sqrt{B_*T}\rfloor+1)^r$ for every natural $r,T$ and subgroup of rank $\le r$. Below includes the **unnormalized** ground bad sum and the regular-form tests. Over includes the ground multipliers and all Néron models (L:249–258,284–286,335–342,367–372). At $g=0$ the group is trivial. The calculation here concerns an auxiliary price on actual representatives. Obtaining those implications from the price is a separate problem. The proposed sufficient price on the chosen representatives is $H(B)\le C_g(2d)^{1000}(1+S_k(B)+\delta_M)$ with $C_g\le(2D)^{\operatorname{ack}(4,g+2)}$. “Representative test (5)” refers to that upstream numbering.

**PROVED-FULL [implication | unchecked | class], exec: false.** Fix $a\ge1$ and integers $R\ge1$, $J\ge0$. Use the following explicit hypotheses.

* **M.** A separated fine scheme $V$ of principally polarized $a$-folds with symplectic full level three over $\mathbb Z[1/3,\zeta_3]$ with the usual functor on fields and DVRs, including the specified root. Work componentwise in a fixed $\overline{\mathbb Q}$, taking both root choices if needed. Write $V$ also for the generic interior.
* **H.** Over a fixed number field containing $K_*=\mathbb Q(\zeta_3)$, take an open immersion of this interior into a projective closure $\bar V\subset\mathbb P^N$, with $\mathcal H=\mathcal O(1)$ representing $\ell\lambda$, $\ell\in\mathbb Z_{\ge1}$. Fix $h_\lambda=h_{\mathbb P^N}/\ell$ once, including on all descendants. Require the section property (4) below for all positive-dimensional integral interior subvarieties after resolving the pair. Section 1.4 gives a sufficient analytic hypothesis and proof independent of (D).
* Use the conventional scheme, line, number-field and height meanings spelled out below for EV and its promised conclusions. These are mathematical hypotheses of the implication. Section 2 distinguishes their present evidence from a kernel instantiation.

Write $Nv=\#\kappa(v)$ for the residue cardinality at a finite place and $\delta_F=[F:\mathbb Q]^{-1}\log|\mathrm{disc}(F)|$ for any number field $F$ (EV:418–419). Set $s_M(z)=f^{-1}\sum_{v\nmid3,\ {\rm bad}}\log Nv$ for marked $z/M$ of field degree $f=[M:\mathbb Q]$. There is a finite set $\mathcal F_{a,R,J}$ of geometric interior points, independent of $M$, such that for **every** such $M,z$ with $f\le R$,
\[
 z\notin\mathcal F_{a,R,J}\quad\Longrightarrow\quad
 h_\lambda(z)\le a(s_M(z)+\delta_M)-J. \tag{1}
\]
The construction is top-down, with just one positive-dimensional solver call per node. In particular for $1\le\beta\le g$, $a=8\beta$, all actual representatives of dimension $\beta$ with $f\le R$ satisfy
\[
 h_\lambda(Z(B))\le a(s+\delta_M)+C_{a,R}.                         \tag{2}
\]
Here $C_{a,R}$ is given by (8) below. Maximize over the finitely many $\beta$ for one $C_{g,R}$ in row two. No choice of $R$ for the unbounded problem is included.

**G3 and the actual marking [theorem | unchecked | class].** In the proposed application take $k=F(A[15])$, $d=[k:\mathbb Q]\le15^{4g^2}D$ by the action on the $2g$ torsion coordinates, and an actual geometrically simple $B/k$ with a $k$-polarization, ordered full level three and a primitive cube root in $k$. Use $S_k(B)=d^{-1}\sum_{v\ {\rm bad\ for}\ B/k}\log Nv$, including primes above 3. For subvarieties the torsion embeds in $A[3]$. One can obtain the root from a polarization divided in geometric Hom by the largest power of 3 that divides it. The quotient is still ground-defined by uniqueness, and acts nontrivially on $B[3]$ since a homomorphism killing it factors through $[3]$. Pair with a rational 3-torsion point using the perfect dual pairing.

First take the field $M\subset k$ fixed by the stabilizer of the **marked** isomorphism class. Polarized group automorphisms form a finite group (discrete isometries of a positive definite lattice over $\mathbb C$). One fixing the level acts in $1+3\operatorname{Mat}_{2\beta}(\mathbb Z_3)$, which has no nonidentity torsion by the 3-adic logarithm. The Tate action is faithful. The unique marked identifications thus satisfy the cocycle, over a finite Galois extension by finite presentation. The pullback of the rigidified Poincaré bundle along the graph of the polarization is a functorial ample line, so polarized projective descent is effective (descend a very ample power and its equations). This gives the unique marked $M$-form recovering the given one over $k$. **Now** set $s=s_M(B)$ away from 3. In particular $K_*\subset M$ and $2\mid f$.

For clarity the principal eightfold can be constructed over this very field. For $\phi:B^4\to(B^\vee)^4$ the product polarization choose $n$ killing its kernel. Take a quaternion multiplication matrix $U$ with $U^tU=mI_4$, $m>0$, $m\equiv-1\bmod n$ by four squares. In the kernel of $\phi\oplus\phi$ the graph $(u,Uu)$, $u\in\ker\phi$, is isotropic by the product pairing and $1+m\equiv0$, and has square-root order. The quotient via $(u,v)\mapsto(v-Uu,\phi u)$ is $Z=(B\times B^\vee)^4$ up to reordering. The polarization descends to a principal one. Indeed the enlarged complex period lattice is integral by isotropy and unimodular by the index, with unchanged positive form, and the unique descended homomorphism is Galois invariant. Duality makes $Z[3]$ rational, so choose a symplectic basis there. Good reduction of $B$ gives good reduction of $Z$, and conversely by the factor projection on Tate modules and the Néron–Ogg–Shafarevich criterion. Thus $s_M(z)=s$ for this point. Its own marked field may be smaller than $M$.

### 1.2 Exact field transfer for both EV contacts

**PROVED-FULL [theorem | unchecked | universal], exec: false.** Fix any EV base $k_0$ and either contact $t$, a point off its target over a number field $L/k_0$ and a finite extension $E/L$ with compatible embeddings. Write $n_F=[F:\mathbb Q]$, $N_F$ for EV:936–938 on the indicated point, $h_v\in\{0,1\}$ for the hit in $L$, and $e_w,f_w,d_w$ for relative ramification index, residue degree and different exponent at $w\mid v$ in $E/L$. With the **same** contact and excluded base places,
\[
 (N_E+\delta_E)-(N_L+\delta_L)=
 \frac1{n_E}\sum_{v}\sum_{w\mid v}\bigl[d_w-h_v(e_w-1)\bigr]\log Nw\ \ge 0 .        \tag{3}
\]
Here $Nw=\#\kappa(w)$, with no extra $f_w$ multiplying its log.

* **Model** (EV:472–482,778–818,920–930). Write $S_L$ for all places above the excluded base primes. At a nonexcluded $v$, properness extends the generic point uniquely to the valuation ring $\mathcal O_{L,v}$ over the counting base. Its composition over $\mathcal O_{E,w}$ is the unique extension there. Any lift in EV:791–792 is over the required base map since the two maps to the affine base agree generically on an integral scheme. The images of the closed points in the **same** model coincide. This works even for a closed target with vertical components and without flatness. Over the ring of $S_L$-integers the extensions glue by finite presentation and separatedness. The inverse closed set misses the generic point, so has finite support.
* **Homogeneous** (EV:229–240,735–748,851–870,889–916). Choose a representative in $L$ and divide by a coordinate of minimal order. For each nonzero equation separately divide by a coefficient of minimal order. The ratios give the required projective coordinates and both minima are zero. Any other primitive representative or primitive scaling differs by a local unit, by the coordinate ratios and homogeneity. For $w\mid v$ the chosen minima stay zero, and the order of the scaled evaluation multiplies by $e_w$ (zero stays zero). Hence the simultaneous strict tests agree. Ignore identically zero equations. Off $D$ at least one evaluation is nonzero. Outside finitely many primes the involved nonzero entries, coefficients and that value are units, so hits are finite.
* Restriction of places carries the exclusion identically up the tower. Thus $h_w=h_v$ and both `finsum`s are ordinary finite sums. By $\sum_{w\mid v}e_w f_w=[E:L]$, subtracting counts gives $N_L-N_E=n_E^{-1}\sum h_v(e_w-1)\log Nw$. Transitivity of the different gives $\delta_E-\delta_L=n_E^{-1}\sum d_w\log Nw$. In a local field remove the maximal unramified part. For the resulting totally ramified extension a uniformizer generates the integers, and each term of the Eisenstein derivative has order at least $e_w-1$. This proves (3), including wild primes.

If hit tests agree only off a finite set $T$ of places of $k_0$, add at most
\[
 \frac{\sum_{w:\ h_{v(w)}=1,\ h_w=0}\log Nw}{n_E}
 \le \rho(T):=\frac1{n_{k_0}}\sum_{\mathfrak q\in T}\log N\mathfrak q
 \le\sum_{p\ {\rm below}\ T}\log p
\]
to the **right** of $N_L+\delta_L\le N_E+\delta_E$. This follows by adding $h_w-h_v$ inside (3). The same price bounds restoring hits omitted at those places in either field. Take the union once for all local discrepancies. With common exclusions (3) costs zero.

**Compositum bound [theorem | unchecked | universal].** For $E=Mk_0$, $\delta_E\le\delta_M+\delta_{k_0}$. At $w$ over $v$ of $M$ and $\mathfrak q$ of $k_0$ over $p$, choose a local integral generator $\theta$ of $\mathcal O_{k_{0,\mathfrak q}}$ over $\mathbb Z_p$ (completed). Such a generator is obtained by adding a uniformizer to a Teichmüller lift of a residue generator in the unramified part. Hensel lifting in the complete finite local ring generated by the sum recovers the unramified generator, then the uniformizer. Its monic polynomial $G$ over $\mathbb Q_p$ factors integrally over $M_v$, with factor $H$ minimal for $\theta$ and $E_w=M_v(\theta)$. The relative different divides $H'(\theta)$ since the trace dual of the full integers lies in the power-order trace dual $H'(\theta)^{-1}\mathcal O_{M_v}[\theta]$. Also $H'(\theta)\mid G'(\theta)$, and $G'(\theta)$ generates the original local different. Hence $d(w/v)\le e(w/\mathfrak q)d(\mathfrak q/p)$. Sum with $\log Nw/n_E$ and use transitivity over $M$. No global monogenicity, disjointness or tame hypothesis is needed.

### 1.3 Good specialization and the price of the model

**PROVED-FULL [implication | unchecked | class], exec: false.** At a prime away from 3 of good reduction over $M$, base change the abelian scheme to $\mathcal O_{E,w}$. The principal polarization and its inverse extend as homomorphisms by the mapping property of abelian schemes over a DVR. Their composites remain identities. The following extra step proves **G1**.

After finite extension a generic ample line inducing the polarization exists. On the regular total space extend a divisor for it by closure. On the geometric special fibre the resulting line induces the specialized homomorphism by functoriality and separatedness. Its top self-intersection stays positive by constancy of the Euler polynomial in the proper flat family and Riemann–Roch. It has a nonzero section by semicontinuity from the generic ample line on an abelian variety. Its square is globally generated by products of opposite translates of that section (the theorem of the square). The resulting morphism is generically finite by positive top intersection. If a curve were contracted, the square would have degree zero also on every translate by algebraic equivalence. This would give a contracted curve through a point of a finite fibre. Thus the morphism is finite onto its image and the line ample. This verifies the geometric special-fibre polarization, also in residue characteristic 2. Prime-to-characteristic 3-level extends by finite étaleness over the normal DVR, including the inverse and pairing identities. By **M** this is a point of the interior over the DVR.

Spread the open identification $V\hookrightarrow\bar V$ over $\mathcal O_{k_0}[1/N]$. Take $N$ divisible by 3 and all rational primes under denominators of the finite equations, charts, maps, inverses and cover/identity certificates in this spread. Such an $N$ exists by finite presentation. With finite diagrams one can enumerate multiples of 3 and clear denominators in these certificates. Write $S_0=\{\mathfrak q:\mathfrak q\mid N\}$, with $\rho(S_0)\le\log\operatorname{rad} N$. This describes precisely which finite input is needed to give a prime list.

For a projective resolution $\pi_V:X\to\bar V$ of a stratum closure, put $D_X=(\pi_V^{-1}(\bar V\setminus V))_{\rm red}$. Take as proper model the projective graph closure over this ring, and as target the inverse image of the **complement of the spread interior**. Its generic preimage is exactly the required support. For an $E$-point above $z$, the projected valuation-ring extension agrees with the good interior extension by separatedness of the projective model of $\bar V$. Thus no hit is possible there, even if reduction leaves the birational open. Hits elsewhere outside $S_0$ lie over bad primes of $M$ away from 3. Since $\sum_{w\mid v} f(w/v)\le [E:M]$,
\[
 N_E\le s_M(z).
\]
This upper bound costs **zero** for primes in $S_0$, because EV itself omits them. If they remain in the count without a verified specialization, the upper bound becomes $s_M(z)+\rho(S_0)$. With a homogeneous embedding use equations for the reduced boundary in that embedding and spread equality of supports with the graph target. Invert also primes of coefficient denominators and common content of each nonzero form, and of the finite radical-containment identities in both directions on affine charts. Primitive reduction then gives the same test outside that enlarged $S_0$. There is no need to construct a regular integral toroidal model.

### 1.4 A sufficient section theorem using only interior modular forms

**PROVED-FULL [implication | unchecked | class], exec: false.** Let $W$ be a positive-dimensional geometrically integral closed subvariety of $V_{\overline{\mathbb Q}}$. Take a smooth projective log resolution $X$ of its closure with the above simple normal crossings (SNC) boundary, birational and an isomorphism on a dense interior open. Set $H=\pi_V^*\mathcal H$, $A_X=\omega_X(D_X)$. The section property used in **H** is
\[
 \exists t\in\mathbb Z_{\ge1},\quad m=2a\ell t,\quad r=3t,\quad
 0\ne\sigma\in H^0(X,A_X^m\otimes H^{-r}).                         \tag{4}
\]
Here and below powers denote tensor powers. $H$ is generated and big. Pullback of the image's degree-$n$ polynomials modulo its ideal injects into sections of $H^n$ and has a positive Hilbert leading coefficient in dimension $\dim X$. Thus a fixed integer times the dimension of sections dominates $n^{\dim X}$ for all large $n$, enough for EV:350–352.

Sufficient extra input for (4) is Siegel uniformization of the fine interior and a projective embedding as in **H** (just the projective and line data, without assuming (4)) whose coordinates are scalar modular forms of weight $\ell$, holomorphic at all cusps, giving the usual Hodge metric on the interior. In particular every full symplectic translate has a Fourier expansion with positive semidefinite indices in a fixed rational lattice. Here is a derivation bypassing the choice of toroidal extension frame.

On the immersion locus use the metric $G$ from $i\partial\bar\partial(-\log\det Y)$, $Y=\Im\tau$. In centered symmetric disk coordinates $Z$ the potential up to pluriharmonic terms starts with $\operatorname{tr}(ZZ^*)+\tfrac12\operatorname{tr}((ZZ^*)^2)$. First derivatives of the metric vanish at the origin. The negative mixed fourth derivative in directions $U,V$ is
$-\operatorname{tr}(UU^*VV^*)-\operatorname{tr}(U^*U V^*V)\le0$.
For $U=V$ divide by $(\operatorname{tr} UU^*)^2$ to get sectional curvature $\le-2/a$ by Cauchy–Schwarz. Gauss subtracts a squared norm on the submanifold. Summing from the tested unit direction in an orthonormal frame gives $-\mathrm{Ric}(G)\ge(2/a)\omega_G$. With $q$ a reduced local boundary equation and $e$ a frame of $H$, the local weight
\[
 \log(|q|^2\det G)+\frac{2}{a\ell}\log\|e\|^2
\]
is plurisubharmonic for $K_X+D_X-\frac{2}{a\ell}H$, since $i\partial\bar\partial\log\|e\|^2=-\ell\omega_G$. The determinant is locally bounded above at interior rank drops, so the weight extends there. It is finite on a dense open because the characteristic-zero map to the interior is generically immersive.

At a smooth boundary point take a transverse punctured disk times a small polydisk, $q=\exp(2\pi i u)$, $T=\Im u\ge1$. Lift the period map to the upper half-plane times the polydisk. Schwarz on the transverse cover and on fixed smaller tangential disks bounds $|q|^2\det G\ll T^{-2}$ by Hadamard. For example the disk derivative bound follows by moving the image to the centered bounded domain and applying Cauchy's estimate, with transverse scale $T$ upstairs. Uniformly for $0\le\Re u\le1$, one has
$cT^{-1}I\le Y\le CTI$ by upper half-plane Schwarz–Pick applied to $b^t\tau b$ for each real unit $b$, starting at $\Re u+i$ where the images range over a compact set.

To bound a coordinate form $F$ chosen nonvanishing as a section of $H$ near the boundary point, first translate $\Re\tau=X_0$ into a bounded box. For a full integral symplectic transformation with lower blocks $C_0,D_0$ the transformed imaginary part $Y'$ satisfies
\[
 (Y')^{-1}=(C_0X_0+D_0)Y^{-1}(C_0X_0+D_0)^t+C_0Y C_0^t.
\]
The shear by bounded $X_0$ has bounded inverse. The integral full-rank row matrix $[C_0,D_0]$ has squared volume at least one by its minors. Thus $\det Y'\ll T^a$ uniformly. Choose a transform maximizing this determinant (the reciprocal is a positive definite squared norm on the discrete nonzero exterior products of these rows). For any primitive integral vector make it the first basis vector, translate the real diagonal entry to $[-1/2,1/2]$, then invert the first symplectic pair. Inversion multiplies the determinant by $|\tau'_{11}|^{-2}$, so maximality gives $|\tau'_{11}|\ge1$ after translation. Hence the lattice minimum in squared length is at least $\sqrt3/2$.

An integral basis change now gives $Y'\ge b_a I$ with $b_a=(\sqrt3/2)3^{1-a}$. Indeed successively take shortest primitive vectors in orthogonal projected lattices and reduce Gram–Schmidt coefficients into $[-1/2,1/2]$. Successive squared orthogonal lengths are at least $3/4$ of the preceding one by lifting and reducing along the preceding shortest vector. For the unit triangular change of basis the inverse has row and column sums of absolute values at most $(3/2)^{a-1}$ by triangular substitution, giving the stated bound. On $Y'\ge b_a I$ all the finitely many slash translates of $F$ are bounded. Fourier coefficients times the exponential at $b_a I/2$ are bounded by integration on the real torus, and the remaining exponential decays in the trace, with only polynomially many semidefinite indices of bounded trace. Invariance of the Petersson norm therefore gives $\|e\|^2=|F(\tau)|^2(\det Y)^\ell\ll T^{a\ell}$ in this frame. The two log growth terms cancel exactly.

Extend the bounded-above weights across the smooth boundary, then across codimension at least two by plurisubharmonic extension. The resulting positive singular metric gives pseudoeffectivity by the projective positive-current criterion. Adding $H/(2a\ell)$ gives a big rational class, hence (4) after clearing multiples. Complex sections imply a nonzero section over the field of the data by flat base change for global sections. The analytic bounds here prove **existence** only. The algorithm below can search for an algebraic certificate without estimating any of these analytic constants. The requisite arithmetic modular-form realization is isolated in §2.

### 1.5 From a stratum to actual EV heights and finite codes

**PROVED-FULL [implication | unchecked | class], exec: false.** Use a common algebraic closure. At a node enlarge $k_0$ to a number field defining this $W$, the resolution, morphisms and all finite section data. Keep $\ell$ and the projective coordinates of $\bar V$ unchanged. For EV:954–988 take base $k_0$, the smooth projective integral $X$ just constructed, the ideal of $D_X$ (no extra divisor above the interior), error line $H$, and **$Y=X$, modification the identity**. The resolution map to the stratum is a different map. SNC gives EV:360–366 in local regular parameters, with empty product off the support. Smoothness gives differentials of rank $\dim X$ and their top exterior power, and the defining section gives $\mathcal O(D_X)$. Hence the line selected in EV:432–442 is isomorphic to $A_X$. Transport the presentation across that isomorphism and the identity pullback. These are conventional mathematical identifications of EV:314–395,446–459.

**Removing the height error explicitly.** Take a very ample $P$ so positive that $T_0=P\otimes A_X^{-1}$ is generated. Write $p_i$ for embedding sections of $P$, $t_j$ for generators of $T_0$, $u_l$ for the fixed generators of $H$. Present the log line by $(P,T_0)$ and the error by $(H,\mathcal O)$ with lists $(u_l)$ and $(1)$. Thus
\[
 h_{KD}=h([p_i])-h([t_j]),\qquad h_A=h([u_l])=\ell h_\lambda.
\]
EV:250–264,638–680 takes a generating list in a fibre basis, then the height over the field **generated by the entries**, divided by its degree. Generation prevents the all-zero list. Two bases give proportional vectors. Passing to a common number field preserves the normalized height by local degree summation, and common scaling cancels by the product formula. This also handles the arbitrary choice in `Generator.height`. No height is evaluated on a different model by an unpriced $O(1)$.

Replace $(t,m,r,\sigma)$ in (4) by a common multiple and the corresponding power if necessary. Serre vanishing for the ideal of $X$ in the $P$-embedding gives degree-$m$ polynomial representatives
\[
 F_{lj}(p)=\sigma u_l^r t_j^m\quad\text{in } P^m.
\]
Choose an **integral** primitive element $\alpha$ of $k_0$ with monic polynomial $G(Z)=Z^b+\sum_{i<b}g_i Z^i$ (here $b=[k_0:\mathbb Q]$ denotes its polynomial degree only). Clear all rational denominators by a *single* scalar on the whole vector of polynomials, absorbing it into $\sigma$. For coefficients $\sum_i c_{lj,\nu,i}\alpha^i$ of monomials $p^\nu$, take
\[
 B_\alpha=1+\max_{i<b}|g_i|,\qquad
 U=\max\left(1,\max_{l,j}\sum_{\nu,i}|c_{lj,\nu,i}|B_\alpha^i\right).
\]
At finite places the coefficients are integral. At every complex embedding the row sum is bounded by $U$ by the root bound. Off $\mathrm{div}(\sigma)$ the product list has height exactly $r h_A+m h([t_j])$, bounded above by $m h([p_i])+\log U$. Hence
\[
 \frac{3}{2a}h_\lambda\le h_{KD}+\frac{\log U}{m},\qquad
 \varepsilon=\frac1{2a\ell},\qquad \varepsilon h_A=\frac1{2a}h_\lambda .  \tag{H5}
\]
All data here are finite once the indicated searches terminate. In particular $U$ is computed before the solver cut.

**Encoding recipe** (EV:171–201,492–562,571–623,690–706,765–835,851–904,994–1007).

1. Present $k_0$ by the minimal polynomial of $\alpha$ and keep the chosen embedding. After clearing denominators on field generators, one may search integer linear combinations for full power-basis rank. In `Coeff` put rationals in ascending degree, each with positive denominator. Use the actual monic minimal polynomial for `Represents` and the same $\alpha$ for every coefficient, guard and output. `Poly` records zero-based variable indices repeated for powers and a coefficient. Decode even a returned missing variable as zero, and a zero rational denominator as zero.
2. One nonempty affine patch suffices. On a standard $P$-chart shrink to a dense principal open where chosen $T_0,H$ generators trivialize and all coordinate expressions are regular. A principal localization adds a variable $v$ and equation $vg-1=0$ for the inverted polynomial $g$. Use generators of that affine algebra and generators of the relations, with arity. Sections define raw functions on the patch (extend arbitrarily off it). This gives `Gen` by affine generation and `EqPatch.Encodes` over **every** extension field by the universal property. The identity is an isomorphism over it.
3. For each of the two pairs of lists give ratios in those trivializations, with the chosen entry 1. On this patch they are polynomials in the generators, so a recipe can consist of one clause with zero auxiliaries, no tests and those outputs. On refinements use finite principal opens with a nonzero test and auxiliary $y$ satisfying $yg=1$. Every output is in the indicated value list and at least one exists. This is `Realizes`, which requires no enumeration of bases.
4. Put the rational integer $N$ of §1.3 in the guards as a constant coefficient. It is nonzero and nonunit at every excluded base place. `Excludes` is one-way. For the model set `projective=false`, give a finite affine cover of the **whole** model and target ideal generators on every chart over the counting base. On the preimage of each chart in the generic input patch use a finite principal cover and the preceding inverse clauses to output exactly its coordinate tuple, with no outputs elsewhere. This is `Graph` in both directions, including for arbitrary structure embeddings. Encode the chart equations after inclusion in $k_0$ using $\alpha$ in the same order. Their germs are all nonunits exactly on the closed target. This gives EV:797–817,881–885, including charts whose generic overlap is empty. Alternatively take `projective=true` and exactly one pair of the embedding-coordinate recipe and homogeneous equation list of §1.3. The standard coordinate ratios give `HasCoordinates` under local-ring base change. The list must cut out the support over all fields.
5. Pack `((minpoly, [(EqPatch, (hKD, hA, contact))]), (degreeBound, (1,2aℓ)))` with patch lists aligned indexwise. `coverage` alone would only give $\exists\alpha,u$ for a **given** problem. The preceding construction specifies how to produce the data from finite diagrams.

### 1.6 Correct point field, cut and descending algorithm

**PROVED-FULL [implication | unchecked | class], exec: false.** Start with the geometric components of the whole interior for this $a$. At a positive-dimensional node let $W^\circ\subset W$ be a dense open above which $X\to\bar W$ is an isomorphism. For $z\in W^\circ$ over $M$ the inverse gives $x\in X(E)$, $E=Mk_0$. The $L$ in EV:409–416 is **$k_0(x)$**. On an affine chart adjoin the images of the generators to $k_0$. Their relations give a point over this finite field, and any intermediate field of descent contains all those images, proving minimality. On this open $L=k_0(z)$ in the sense of residue coordinates over $k_0$. In particular
\[
 [L:k_0]\le[E:k_0]\le [M:M\cap k_0]\le f/2
\]
since we included $K_*$ in both fields. The middle inequality follows by spanning, without a disjointness claim. Thus $b_{\rm EV}=\max(1,\lfloor R/2\rfloor)$ works, or simply $R$ without exploiting the shared root. $R=1$ gives no actual marked inputs. Minimality of $M$ for the original marking of $B$ does not imply minimality of $E$ for the principal image. This is a **relative** degree over $k_0$. No factor $[k_0:\mathbb Q]$ enters the degree bound and EV has no varying-base cost.

EV:1013–1026 gives a unique lift (here $x$) and the estimate with $N_L+\delta_L$ for the minimal field. In particular $E$ need not be an admissible `FieldOfDefinition`. For a valid cut $(i,p)$ use precisely the open $U_i\cap\{p(\alpha,\mathbf z)\ne0\}$. A regular germ on the patch is a unit exactly on this open. The complement $Z_{\rm EV}$ is proper closed by `Solved`, and includes **everything off that patch**. Exclude $D_X$ separately. Combining (3), §1.3, (H5) and the compositum bound, on the remaining good locus
\[
 \frac{h_\lambda}{a}\le N_L+\delta_L+C+\frac{\log U}{m}
 \le s_M(z)+\delta_M+\underbrace{\delta_{k_0}+\rho+\frac{\log U}{m}}_{B_W}+C. \tag{6}
\]
Use $\rho=0$ for the common model just built. In the variant of §1.2–3 charge the union of the exceptional base places once by discarding **all** their downstairs contributions first and applying the same comparison outside, retaining the full different.

* With `solve_correct` the output includes an integer $C>0$. Store $a(B_W+C)$ as a node allowance and take a maximum over positive nodes and zero-dimensional prices at the end.
* With `prescribed_correct` in **positive dimension**, prescribe
\[
 C=-\Bigl(\operatorname{bits}|\mathrm{disc}(k_0)|+
       \operatorname{bits}N'+\operatorname{bits}U+\lceil J/a\rceil\Bigr), \tag{7}
\]
where $\operatorname{bits}n=1+\lfloor\log_2 n\rfloor$ for $n\ge1$ and $N'=1$ for zero loss or the product of rational primes under the priced places. Since $\log n\le\operatorname{bits}n$, (6) gives (1). This avoids deciding equality of real logarithms. The solver may change the cut when $C$ changes.

**G2.** Put $X^o=X\setminus D_X=\pi_V^{-1}(W)$ as the preimage of the interior in the stratum closure. It is proper over $W$ by base change. Recurse on the geometric irreducible components, with reduced structure, of
\[
 (W\setminus W^\circ)\ \cup\
 \pi_V\bigl(X^o\cap(Z_{\rm EV}\cup\mathrm{div}\,\sigma)\bigr).
\]
The second image is closed in $W$ by properness. It has strictly smaller dimension since its source does, and the first term is also proper. The union is proper by irreducibility. A useful implementation takes the complement in $W^\circ$ of the surviving open under the inverse isomorphism and adds all of $W\setminus W^\circ$. Arithmetic equations for the complement are obtained by chart localization and elimination or projective images. Do not take a zero locus after homogenization without the missing-patch complement. Re-resolve each child from its **own** closure in $\bar V$, with boundary just the inverse of the original exterior. A parent cut is not a new contact divisor. Choose its field and new EV packet only then. Fields, coefficients, guards, discriminants, degree of the actual lift and cuts can change. The uniform EV bound above survives these changes. Finite branching and strict dimension decrease give depth at most $\dim V$ positive-dimensional calls along a branch.

**Dimension zero.** Decompose the reduced finite locus into geometric points, retaining all embeddings over the field of the equations. Ignore empty components. Record the interior points in $\mathcal F_{a,R,J}$ and evaluate their original projective coordinates. No solver or section is needed. For $z=[1:z_1:\cdots:z_N]$ after reindexing, a safe allowance is $\ell^{-1}\sum_i(\log\|P_i\|_1)/\deg P_i$ for primitive integral minimal polynomials $P_i$ of $z_i$ (coefficient sum norm). Indeed the projective height is at most the sum of scalar heights by local maxima, and Mahler measure is at most the coefficient sum norm. These prices are taken only once, never added along a branch.

### 1.7 Exact leaf price and non-vacuity

**PROVED-FULL [theorem | unchecked | class], exec: false**, under (1) and **M**. For a leaf $z$ take its own field $\kappa_z$ as a point of the fine scheme over $K_*$, regardless of the field used to write the projective embedding or resolve its ancestors. Thus $K_*\subseteq\kappa_z\subseteq M$ for each realization. The bad support away from 3 pulls up exactly. Indeed if the variety becomes good over an extension, inertia downstairs has finite image on the 3-adic Tate module by Néron–Ogg–Shafarevich. That image is trivial since the level forces it into the torsion-free congruence kernel. Good reduction persists upwards. The same reasoning applies to $B$ and the extension $k/M$, yielding $s\le(d/f)S_k(B)$ by residue-degree summation in the other direction (at least one place lies above each bad prime).

The sum proof of (3) applies to any such support. Hence $s_{\kappa_z}+\delta_{\kappa_z}\le s_M+\delta_M$. The least nonnegative intercept in (2) **for all level-three principal points over fields of degree at most $R$** is exactly
\[
 C_{a,R}=\max\left(\{0\}\ \cup\
 \left\{h_\lambda(z)-a(s_{\kappa_z}(z)+\delta_{\kappa_z})\ \middle|
 z\in\mathcal F_{a,R,0},\ [\kappa_z:\mathbb Q]\le R\right\}\right). \tag{8}
\]
Indeed all other points need no allowance, and each term occurs over $\kappa_z$ by the fine moduli property. This may overpay on just the actual $Z(B)$. For an upper bound alone simply use the largest raw nonnegative leaf height, including irrelevant leaves if desired. In the `solve_correct` variant also include the positive node allowances from (6), giving an upper bound only.

Given an integral fine atlas, test good reduction off 3 at a leaf by whether the point extends. Both directions follow from §1.3 and the universal family. A generic point in an affine chart extends there precisely when the generators are integral at the place. Any extension with closed point in that chart factors through it. Hence one chart supplies finitely many possible bad denominators, then all charts decide them. Compute $\kappa_z$ by adjoining chart coordinates over $K_*$. All terms of (8) are logs of positive real algebraic numbers, including the height by the finite ideal norms and archimedean absolute values of algebraic entries. Maxima can be taken by algebraic comparison after exponentiation. This gives an exact post-output test, even at equality.

**Satisfier [theorem | unchecked | instance].** Take $B:y^2+3xy+2y=x^3$ over $\mathbb Q$, also as the original $A$. Here $(b_2,b_4,b_6,b_8)=(9,6,4,0)$, $c_4=-63$, $\Delta=-216$, $j=9261/8$. The points $(0,0)$ and $(-1,-\zeta_3)$ lie on it, have distinct abscissae and are killed by 3 since the division polynomial is $3x^4+9x^3+18x^2+12x$. They form a basis. With the canonical polarization and root, $M=K_*$, $f=2$, $\delta_M=(\log3)/2$. The nonintegral $j$ excludes CM and forces bad reduction at the inert prime 2 even after extension. The displayed discriminant gives good reduction away from 2 and 3. Thus $s=\log2$, $a=8$, and $R=2$ is attained. This is a genuine input, with no claim about its unknown solver branch.

**Small boundary and excluded cases [theorem | unchecked | instance].** For a separate explicit EV packet take $k_0=L=K_*$, $\alpha=\zeta_3$ with polynomial $1+Z+Z^2$, $E=K_*(\sqrt5)$, $R=4$, $b_{\rm EV}=2$. Take $\mathbb P^1$, boundary $0,1,\infty$, $P=H=A_X=\mathcal O(1)$, $T_0=\mathcal O$, $a=8,\ell=t=1$. In $[X:Z]$ coordinates use $\sigma=Z^{13}$, $m=16,r=3$, so $U=1$. Choose the affine patch $Z=1$ with arity one and no equations, both height pairs $([x,1],[1])$, homogeneous contact $XZ(X-Z)$ with output $[x,1]$ and guard 6 excluding places over 2 and 3. All outputs are single unconditional polynomial clauses.

At $x=5$ only 5 hits. It is inert in $K_*$ and ramifies tamely in $E/L$ with $e=2$. The discriminants $-3,5$ are coprime, giving $|\Delta_E|=3^2 5^2$ by the product integral basis. Thus
\[
 N_L=\log5,\quad N_E=\tfrac12\log5,\quad
 \delta_L=\tfrac12\log3,\quad\delta_E=\tfrac12\log15.
\]
Equality holds in (3) despite $[L:k_0]=1<[E:k_0]=2$. At prescribed $C=0$ the pointwise EV inequality holds here. At $x=2$ it fails since $N_L=0$ and $2^{15}>3^8$, so **every** valid such cut excludes 2. The point 1 is forbidden by $D_X$ independently of a cut. The degree test admits $\sqrt5$ at equality and excludes $\sqrt[3]2$ (the cubic has no root in the quadratic base). For a wild check use $\mathbb Q(i)/\mathbb Q$, $x=2$ with the same boundary and no excluded primes. The counting loss is $(\log2)/2$, the different pays $\log2$. In dimension zero $\operatorname{Spec}\mathbb Q$, empty boundary, trivial lines with lists $[1]$ and no hits, take the identity modification, a single whole patch, degree bound 1 and positive tolerance. The trivial error line is big in dimension zero. An integer $C=-1$ would require $0\le-1$ since no proper closed set can exclude the point.

**Finite arithmetic receipt [theorem | unchecked | finite_test], exec: true for this receipt only.** As a separate local check, Python integer and rational operations gave $(-63,-216,9261/8)$, zero for the division polynomial at $0,-1$, no roots of $x^2+x+1$ modulo 2 or 5, and $32768>6561$. The determinant by permutation expansion of $\left(\begin{smallmatrix}2&-1\\-1&-1\end{smallmatrix}\right)\otimes\left(\begin{smallmatrix}2&1\\1&3\end{smallmatrix}\right)$, the tensor trace matrix, was $225$.

**Verifier limits.** The examples have independent paper derivations above. No machine result is load-bearing. Hashes, small arithmetic checks and report preflight do not check the analytic or scheme arguments, produce an EV output, bound its size, certify an exception list, or instantiate any Lean theorem.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 What effectiveness has been obtained

**CONDITIONAL [implication | unchecked | class], exec: false.** Four levels of information have different quantifiers.

1. **Abstract uniform recursion.** EV:1042–1054 gives one partial recursive function per theorem before the quantifiers over codes, problems and primitive elements. On every promised encoding it halts, for the second theorem at any supplied integer and positive dimension. There is no promise of a validity test or of behavior off-domain. EV:1035 neither picks the code uniformly nor turns an unspecified geometric object into equations. On a fixed finite root presentation the following construction composed with a witness proves existence of a recursive procedure in $R,J$ on the stated domain.
2. **Uniform construction from finite data.** Supply the number fields, projective and affine equations, integral interior atlas with transition functions, generic open immersion and inverse, weight $\ell$ and coordinate sections as in §1.1. The promise includes the analytic or algebraic section hypothesis for all needed strata. Use number-field arithmetic, geometric prime decomposition and elimination, projective log resolution in characteristic zero and linear algebra on coherent sheaves. Concretely one may search projective graphs of smooth birational models with inverse identities on a dense open, exhibiting smooth boundary components, transverse intersections and set equality to the inverse exterior by radical tests. Existence follows from resolution of pairs. After shrinking the open there is no need to certify an isomorphism over singularities. Compute the determinant of differentials and divisor transitions on charts. Search twists and sections with generating certificates and the polynomial identities of §1.5 by dovetailing finite coefficient lists. Gluing equalities, generation by unit ideals, nonvanishing at the generic point and polynomial representation are finite ideal tests. Serre generation, (4) and vanishing guarantee success. This avoids a required *a priori* bound on the first successful power. The child inputs are computed from actual cuts. Algebraic extension coefficients can be represented by defining polynomials and isolating data. This is a paper algorithm on promised finite data, without an implemented encoder. For fixed $a$ finite data whose existence is granted can be hardwired nonuniformly. Uniform production of this arithmetic moduli presentation from $a$ alone has not been supplied here.
3. **Extraction.** The frozen `Partrec` existentials in Prop specify neither a runnable index here nor a time bound. The conventional geometric proofs still need a precise implementation and a correctness bridge for EV's encoding and decoder. An actual solver index with its encoding, or a separate effective proof implementing one, and the arithmetic atlas would make the procedure runnable. No conclusion of inherent noncomputability follows.
4. **Numerical price.** Even given a running solver, (7) prescribes only the integer in the inequality. It gives no degree, coefficient height or field bound for the next closed set. Evaluating (8) or majorizing it separately is essential. The same applies if one uses the weaker safe maximum in §1.6. Computable dependence alone gives no comparison with a specified Ackermann value.

**U1 and U2 [implication | unchecked | class].** The varying-base relative-charge theorem is unused. In particular no reading of its `ramificationIdx` is needed for (6). EV still requires the ordinary-to-Lean identifications for smoothness, properness, Krull dimension, SNC ideals, sheaf pullback, differential and exterior universal properties, tensor and fibre evaluation, absolute height, discriminant and valuation normalization, and the `Partrec` coding. These are paper uses of the definitions, without a kernel bridge. A proof about another comparator does not verify these uses.

For the actual moduli application one must supply **M** and **H**, including their number-field and integral realizations. The classical fine-moduli and Baily–Borel inputs needed by §1.4 are the complex uniformization, level-three arithmetic projective Satake data with the indicated interior immersion, a common positive weight giving basepoint-free projective coordinates there and on the closure, and the holomorphic cusp expansion of those forms in Hodge normalization. These specific external inputs are fenced here. The proof in §1.4 uses no smooth toroidal compactification or identification of its extended invariant-differential frame, because it estimates the norm of a nonvanishing Satake coordinate on the resolution itself. The original route would have to justify both of those Faltings–Chai inputs. A different Weil height for the same rational line needs its upper comparison constant added to (2). For two explicit projective embeddings by powers of the same ample line, raising to a common sufficiently high power, writing powers of the second coordinates as homogeneous polynomials in the first, and applying the coefficient bound of §1.5 gives such a constant.

**The left inequality of (D) is separate.** To use
\[
 8h_{\rm st}(B)=h_{\rm st}(Z)\le h_\lambda(z)+c_a,\qquad c_a\ge0, \tag{9}
\]
one needs the stable normalization, duality and product law, and a one-sided comparison with exact leading coefficient. On the proposed theta route this includes the normalized Pazuki estimate, identification of the theta-null height, the lower bound for the reduced imaginary determinant, and the arithmetic extension and weight of theta nulls on a compatible finer cover (the remaining theta part of U2). If power $2n$ of those coordinates gives sections of $\lambda^n$ with no common interior zero and a uniform section bound, then $2n h_\Theta\le n h_\lambda+O_a(1)$ by projective evaluation. The factor is essential. Passing to a cover for this absolute height comparison must not replace $M$ in the count. Neither those inputs nor a numerical $c_a$ are proved here. G1–G3 are addressed on paper above, conditional on the stated standard moduli data, with no audited or kernel status.

### 2.2 G4 and the explicit cap still needed

**CONDITIONAL [implication | unchecked | class], exec: false.** Assume (9) for this paragraph. For $f\le R$ one obtains
\[
 H(B):=1+\max(0,h_{\rm st}(B))\le\beta(s+\delta_M)+Q_{a,R},
 \qquad Q_{a,R}=1+(C_{a,R}+c_a)/8.
\]
Consequently
\[
 \frac{H(B)}{(2d)^{1000}(1+S_k(B)+\delta_M)}
 \le \frac{\max(\beta d/f,Q_{a,R})}{(2d)^{1000}}
 \le \frac{\max(\beta,Q_{a,R})}{(2f)^{1000}}.                    \tag{10}
\]
This uses $d\ge f$ and the weighted average of the coefficients of $1,S_k,\delta_M$. Since $f\ge2$, a sufficient numerical comparison for the bounded branch of representative test (5) is
\[
 \max\bigl(g,\max_{1\le\beta\le g} Q_{8\beta,R}\bigr)
 \le 4^{1000}\,2^{\operatorname{ack}(4,g+2)}.
\]
Indeed $D\ge1$. A sharper test at a specific record uses $(2D)^{\operatorname{ack}(4,g+2)}$ on the ratio in (10). Failure of this sufficient upper bound would not refute the archive. Alternatively if a numerical $c_a$ is known, take $J\ge c_a+8$ in (1). Then outside the leaves $H(B)\le\max(1,\beta(s+\delta_M))$ and only the leaf values need testing.

To see exactly where a bound on $f$ would come from, **add** as an independent hypothesis the first-row estimate $h_\lambda\le a s+U_g f^{1/4}(1+\delta_M)$ with $U_g\ge0$. Since $\beta\ge1,\delta_M\ge0,f\ge1$, the corresponding bound on $H$ has remainder at most $A f^{1/4}(1+\delta_M)$ with $A=1+(c_a+U_g)/8$. A failure $H>2\beta(s+\sqrt f(1+\delta_M))$ forces $f<(A/(2\beta))^4$ by the strict $s$-coefficient slack. Choosing an integer $R$ at least this large, the second estimate then implies
\[
 \beta\bigl(s+(2\sqrt f-1)\delta_M+2\sqrt f\bigr)<Q_{a,R}.
\]
Here $2\sqrt f-1\ge1$. This bounds both $s$ and $\delta_M$, and then the height. Hermite–Minkowski and Northcott now apply to fields and to the fixed projective coordinates of bounded degree (over a fixed field of definition). Bounded support follows by bounding each norm. The product identity in (9) gives finitely many possible stable height values from the finite principal list. Outside the failure records one has $H\le2\beta(s+\sqrt f(1+\delta_M))\le2gd(1+S_k+\delta_M)\le g(2d)^{1000}(1+S_k+\delta_M)$. On a fixed exceptional record failing the multiplier $g$ test, $H>g(2d)^{1000}(1+S_k+\delta_M)$ bounds $d$, hence $D$, and bounds $dS_k$, so the possible log-integer sums are finite. No finiteness of all ambient varieties follows. The first-row constant, the stable comparison, a usable cutoff $R$, the actual residual prices and the separate projected-count, original-model and representative-to-archive arguments remain outside this reconstruction. In particular EV at one fixed $R$ supplies no all-degree bound.

## 3. HUNCHES & UNEXPLORED BRIDGES

None. The section alternative and the exact leaf formula above are implications with stated hypotheses.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**REFUTED [counterexample | unchecked | instance], exec: false.** A count alone cannot be transported **upwards as an upper bound** $N_L\le N_E$. The $x=5$ packet in §1.7 loses $(\log5)/2$, and the discriminant increases by exactly that amount. Even replacing both discriminant coefficients by any common number less than one fails. If only the upstairs count drops the prime over 5, the combined inequality fails by $(\log5)/2$ as well. These are tests of stronger extrapolations. They do not contradict (3) or the one-sided descent of normalized support used in Question D.

**BARRIER [implication | unchecked | class].** On the affine-line packet any valid returned polynomial $p$ can be replaced by $p(x)(x-n)$ for any integer $n$. The open stays nonempty, and correctness survives restriction. Products give arbitrary cut degree, and the extra zero-dimensional height can be arbitrarily large. Thus `Solved` by itself cannot bound even the raw leaf-height maximum. This does not rule out a specially controlled solver or small **corrected** prices in (8).

**Proposed material erratum, inline only.**

| Source | Claim | Verdict | Replacement and scope | Witness |
|---|---|---|---|---|
| EV:1013–1019 applied to Question D:132–137 | Substitute $Mk_0$ for the minimal EV field by count monotonicity alone, or omit the price for mismatched exclusions | **REFUTED** for that extrapolation | Use $[k_0(x):k_0]\le f$, common tests and (3), or pay the omitted support. The original varying-base application is a different statement. | This report §§1.2, 1.7, $x=5$ over the cyclotomic quadratic base |

## 5. DO-NOT-REDO & KILL CRITERIA

* If a proposed point field has no minimality proof, use the residue-coordinate field. If a contact can disappear outside the common exclusions, stop that comparison until the discrepancy has a price.
* If an alleged child has full dimension, check the inverse isomorphism open, section and patch complement before recursing. If a child lies over the interior, do not include it in the boundary. Never prescribe an integer on a zero-dimensional problem.
* If only coverage, a negative prescribed constant, or finiteness is supplied, keep the numerical comparison open. An oversized raw leaf need not violate (8) or representative test (5).

**GAP | cheapest falsifier | escape.** The unresolved numerical input at fixed $R$ is an upper bound for the actual leaf excesses and the conversion in (9). For a proposed nonnegative intercept $C$ on the principal problem, one marked point of degree $\le R$ with $h_\lambda-a(s_{\kappa_z}+\delta_{\kappa_z})>C$ already disproves it. Start on the first resolved curve, where the patch and section complements and solver zeros are finite. Compare their exact algebraic exponentials as in (8), discarding points over the degree bound. A violation for the stronger principal problem leaves the escape of pricing only actual eightfolds over their true marked fields. To refute the representative price itself requires the true ratio in (10) above its budget on an admissible required representative. A large upper estimate cannot establish such a violation.

The digest below is SHA-256 of the UTF-8 file with only its own 64 hexadecimal digest characters replaced by 64 ASCII zeros, preserving the final newline.

```yaml
completion_record:
  proved: "[theorem | unchecked | universal] For either fixed EV contact off its target, any compatible finite extension satisfies (3). [implication | unchecked | class] For all a,R >= 1 and J >= 0, under M, H and EV, (1) holds off finitely many points, and (8) gives the optimal nonnegative intercept on the full bounded-degree principal locus. Paper, exec: false."
  open_assumptions: "Arithmetic fine and Satake modular data, conventional EV-to-geometry dictionary, uniform root construction, solver extraction and numerical output. For the further price also (9), the independent first row, cutoff and archive bridges."
  hunches: "none"
  refuted: "Count-only upward upper bound, smaller common discriminant coefficient and free asymmetric exclusion fail in the tame quadratic example. Solved alone gives no cut size bound."
  do_not_redo: "Do not replace the minimal field silently, make interior cuts into boundary, prescribe in dimension zero or infer a numerical budget from Partrec."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — reduces a bounded-degree additive constant to an exact finite residual test under explicit geometric and solver hypotheses."
  audit_needed: "Independent review of (3), specialization, the modular growth and positive-current argument, the encoding and height dictionary, top-down recursion and (8). No kernel replay."
  next_attack: "Instantiate the integral and Satake charts on a curve and obtain a concrete prescribed solver cut to evaluate (8) including the missing patch."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_effective_vojta_D2.md 227b13cf110d09662d5a217a52f208d548b9b50d0f75402ec6bf60bbf8bafe2d"
```
