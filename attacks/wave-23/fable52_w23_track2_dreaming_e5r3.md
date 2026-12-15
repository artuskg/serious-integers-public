# One common state for all cuts: a Crofton–von Neumann price, its arithmetic failure, and a pair-keyed decoder · OBS-NS1-COMMON · e5r3 · 14 December 2026

Scope. Ring-fenced Track-2 dreaming seat, Gate D lineage. One candidate object is constructed and shown to have the formal price laws. It survives the pre-registered rectangle falsifier F1 and is then broken as an arithmetic price by a second falsifier F2 devised in this round. The break yields a filter that every later candidate must pass, and the same calculus gives one exact theorem in a second wall (Row 19).
Limit. One lineage. Paper proofs plus floating-point numerics from scratch scripts that are not deliverables. Every new statement is **[unchecked]** pending an independent cross-family audit. **Gate C +0/6, +0/41. Gate D +0/6, +0/41.** No archive statement is proved or changed.
Inputs. Curated endpoints only, byte-identical to pin `3c9b5c5b` at write time: [Wall 1 price](astra63_w23_w1_exists_price_axiom_and_mechanism.md), [CP-W1-199](../persistent/astra63_wall1_common_theory/CP-W1-199.md), *Row 19 audit* *(private archive)*, [Wall 3 Duel 1](astra63_w23_duel1_obs_w3_model_prover.md), [Wall 2 Duel 2](astra63_w23_duel2_obs_w2_sign_prover.md), [Row 31 charts](astra63_w23_lean4341_row31_charts.md), the [ledger](../../STRENGTH_LEDGER.md), the [schema](../../tools/LANE_COMPLETION_SCHEMA.md) and the 41 archive files. Reading limits are in §7.

## 0. Summit

Pattern in the five endpoints. Each wall rejects the theory indexed by one thing at a time and keeps the theory with one common witness. Cut-by-cut rank sums fail the rectangle block law (Wall 1). The element-keyed budget `r(z)` refutes `Row19.Supply` while `cell ν`, keyed on the pair, survives (Row 19). Prime-by-prime local data cannot see a density-zero sign change (Wall 2). One uniform cutoff fails by `Moving.no_uniform` (Row 31). Place-by-place models need one determinant at all places (Wall 3). Candidate formalization: **a supremum of a sum over one common state, never a sum of separate suprema.**

Object. Let $K\subset\mathbb C$ be a number field, $L$ a planar layout with legs $i$ at points $p_i$ and spaces $V_i$, and $0\ne T\in\bigotimes_iV_i$. Let $\mu$ be the motion-invariant measure on affine lines normalized by $\mu\{\ell:\ell\cap[p,q]\ne\varnothing\}=2|p-q|$. For a unit vector $\psi$ and a line $\ell$ missing all legs, let $S_\ell(\psi)$ be the von Neumann entropy (natural logarithm) of the reduced state of $\psi$ on the legs on one side of $\ell$. Define
$$\Xi_L(T)=\sup\Big\{\tfrac12\int S_\ell\big(\psi/\|\psi\|\big)\ d\mu(\ell)\ :\ \psi=\big(\textstyle\bigotimes_iA_i\big)T\ne0,\ A_i:V_i\otimes_K\mathbb C\to W_i\ \text{linear}\Big\},\qquad\Xi_L(0)=-\infty.$$
Lines inducing the same bipartition $c$ of the legs are grouped: $\Xi_L(T)=\sup_\psi\sum_cm_cS_c(\psi)$ with half-measures $m_c=\tfrac12\mu\{\ell\ \text{inducing}\ c\}$. Their sum is half the perimeter of the hull (Cauchy), the width $w$ of the Wall 1 endpoint. Throughout, $h(q)=-q\ln q-(1-q)\ln(1-q)$.

Outcome of the round.
1. Formal side. $\Xi$ has the wire values, the label values, the movement bound, restriction monotonicity, the lower half of the soft block law and super-additivity (§1.1, proved). On at most three legs it is a quantum functional, and on collinear legs it reproduces $\log\Phi_\theta$ on block sums (§2.3). On four legs it reproduces the exact block-law value $7\ln(1+2^{5/7})$ of the rectangle test and is additive on every instance tried (§2.1, numeric).
2. Arithmetic side. **It breaks.** On the modulus family $T_s$ (§1.2) the value depends on $|s|$ at the chosen archimedean place, while `H.height` forces every admissible price to be rigid under changes that are small at a finite place (§1.3). `GAP | falsifier | escape` is logged in §4.
3. Second wall. On the diagonal subfamily the same entropy calculus is a distribution on pairs. Its chain rule gives an exact decoder for Row 19 with geometric means in place of trimmed sup-norm budgets, and it passes the three instances that refuted the audited interface (§1.4).
4. What every later candidate must pass. Corollary R1 of §1.3: on the $3\times4$ rectangle, $\liminf_mH(T_{1+3^m})\ge10\ln2$ for every `ColdPrice` with `height` and the wire value. Rank sums pass this and fail the block law. $\Xi$ passes the block law and fails this. The target lies between the two, and §6 names the theorem to formalize next.

## 1. LOAD-BEARING PROVED

Complete proofs are on the page. None is audited, and none may be used as a premise before audit.

### 1.1 Formal laws of $\Xi$ · [theorem | unchecked | universal] · exec: false

Reading used: legs are the sites, positions may coincide, and operations are leg-local (the endpoint's `Layout.Res` is a product of site-local kernels). Powers group corresponding legs.
* (a) Scalar invariance, and monotonicity under every leg-local linear map, hold by definition. At width zero $\Xi=0$ on every nonzero tensor.
* (b) Rank bound. $\Xi_L(T)\le\sum_cm_c\log\operatorname{rank}_c(T)$, since $S_c\le\log\operatorname{rank}_c$ and local maps do not raise flattening ranks.
* (c) Wires. For any legs $a,b,c,d$ and finite alphabets, $\Xi(I_X^{ac}\otimes I_Y^{bd})=d(a,c)\log|X|+d(b,d)\log|Y|$, and likewise for any product of wires. The upper bound is (b) with $\mu\{\ell\ \text{separating}\ a,c\}=2d(a,c)$. The normalized tensor attains it. There is no incidence condition, as in `W1.wires`.
* (d) Labels. $\sum_{x\in X}\bigotimes_{i\in S}e^i_x$ has $\Xi=w(S)\log|X|$ with $w(S)$ half the hull perimeter of $S$. This matches the block sum of $|X|$ pure tensors and the width formula `W1.quad`.
* (e) Movement. Moving a leg $Y$ by distance $d$ changes $\Xi$ by at most $d\log|Y|$. The orbit is unchanged. Only lines between the two positions change their bipartition (half-measure $d$), and moving one leg across a cut changes the entropy by at most $\log|Y|$ (Araki–Lieb and subadditivity).
* (f) Lower block law. If $T=\bigoplus_jT_j$ with disjoint supports at every leg, then $\Xi(T)\ge w\log\sum_je^{\Xi(T_j)/w}$. For unit $\psi_j$ in the orbit of $T_j$ and a probability vector $p$, the vector $\psi=\sum_j\sqrt{p_j}\psi_j$ lies in the orbit of $T$ and every reduced state is block diagonal, so $S_c(\psi)=H(p)+\sum_jp_jS_c(\psi_j)$ for every cut. Sum with the weights $m_c$ and maximize over $p$ (Gibbs).
* (g) Super-additivity. $\Xi(T\otimes T')\ge\Xi(T)+\Xi(T')$ by product states.
* (h) Convex quadrilateral $a,b,c,d$ in cyclic order. The cuts are the four vertices, $m_v=\tfrac12(d(v,v^-)+d(v,v^+)-d(v^-,v^+))$, and the two crossing pairs, $m_{ab|cd}=\tfrac12(d_{ac}+d_{bd}-d_{ab}-d_{cd})$ and $m_{ad|bc}=\tfrac12(d_{ac}+d_{bd}-d_{ad}-d_{bc})$. Both pair weights are positive in strictly convex position, and one vanishes exactly when the four-point (tree) condition holds. One-leg entropies alone give $d(u,v)=m_u+m_v$, a star metric. The $3\times4$ rectangle has $m_v=1$, $m_{ab|cd}=1$, $m_{ad|bc}=2$, $w=7$.

Not proved: the upper block law and sub-additivity (§2.2). These are the only formal `ColdPrice` laws missing.

### 1.2 The modulus family · [theorem | unchecked | class] · exec: false

For $s\in\mathbb C$ let $T_s=\sum_{i,j\in\{0,1\}}s^{[i\ne j]}\cdot e_i\otimes e_j\otimes e_i\otimes e_j$ on legs $a,b,c,d$ in strictly convex cyclic position. $T_1$ is the pair of crossed binary wires and $T_0$ the binary label. The cross-ratio $\kappa=s^{-2}$ of the coefficient matrix is invariant under diagonal scalings. Put $B=(\sum_vm_v)\ln2+(m_{ab|cd}+m_{ad|bc})\ln4$, the rank bound, equal to $10\ln2$ on the rectangle.
* (i) $\Xi(T_s)=B$ if and only if $|s|=1$.
* (ii) $\limsup_{|s|\to\infty}\Xi(T_s)<B$.
* (iii) Place dependence. Let $t$ be a root of $x^4+4x^3-2x^2+4x+1$. The embedding with $t=(\sqrt2-1)+i\sqrt{2\sqrt2-2}$ gives $\Xi(T_t)=B$. An embedding with $t\approx-4.6116$ gives $\Xi(T_t)<B$. So $\Xi$ is not an invariant of $T$ over $K$. It depends on the inclusion $K\subset\mathbb C$.

Proof.
1. Every $T_s$ has all four one-leg marginals proportional to the identity, since legs $c,d$ copy $i,j$. By Kempf–Ness its $\mathrm{SL}_2^4$-orbit is closed, and its critical points form one orbit of $\mathrm{SU}_2^4$ up to scalars.
2. The marginals of $T_s$ on $ab$ and on $ad$ are diagonal with spectrum $(1,|s|^2,|s|^2,1)/(2+2|s|^2)$, of entropy $\ln2+h(1/(1+|s|^2))$. This is $\ln4$ iff $|s|=1$, which gives "if" in (i).
3. Let $\Xi(T_s)=B$. The functional is continuous on the compact projective orbit closure, so some $\psi^*$ in it has all six entropies maximal. Then $\psi^*$ is critical, hence semistable, and some homogeneous invariant $P$ of degree $e>0$ has $P(\psi^*)\ne0$. Write $\psi^*=\lim c_ng_nT_s$ with $g_n\in\mathrm{SL}_2^4$. Then $c_n^eP(T_s)\to P(\psi^*)$ keeps $|c_n|$ away from $0$ and $\infty$, so $\psi^*\in\mathbb C^\times\mathrm{SL}_2^4T_s$ by closedness. By step 1 it is unitarily equivalent to a multiple of $T_s$, and step 2 forces $|s|=1$.
4. For (ii), suppose near-maximizers along $|s_k|\to\infty$ converge to $\psi_\infty$ with all entropies maximal. The identities $P(\psi)Q(T_s)=Q(\psi)P(T_s)$ for invariants of equal degree pass to the limit $T_s/s\to T'=e_0e_1e_0e_1+e_1e_0e_1e_0$. So $\psi_\infty$ and a multiple of $T'$ are polystable with equal invariants and lie in one closed orbit, while the pair entropy of $T'$ is $\ln2$.
5. (iii) is (i) at the two embeddings, where $t+1/t=2(\sqrt2-1)$ or $-2(\sqrt2+1)$. ∎

### 1.3 Place-wise rigidity and the break · [implication | unchecked | class] · exec: false

Lemma R. Let $H$ be a `ColdPrice` on $K$ with `H.height` in the endpoint's reading (statement F, lines 21–23 there). Let $T\ne0$ be integral, $p$ a rational prime and $c>0$ with $c\log p>\sum_{v\mid\infty}n_v\log F_v(T)$. If $Z_m$ are tensors over $K$ of the format of $T^{\otimes m}$ such that $T^{\otimes m}-Z_m$ is $p^{\lceil cm\rceil}$ times a tensor integral at all $v\mid p$, then for every $\delta>0$ and all large $m$, $H(Z_m)>m(H(T)-\delta)$.
Proof. Take the place set $\{v\mid p\}$ and rates $r_v=c\log|p|_v$. In the endpoint's normalization $|p|_v=p^{-1}$ and $\sum_{v\mid p}n_v=1$, so $\sum n_vr_v=-c\log p$ and $F_v(T^{\otimes m}-Z_m)\le e^{mr_v}$. Unbounded success would give $-c\log p+\sum_\infty n_v\log F_v(T)\ge0$. ∎
The normalization was checked against the endpoint's own small-power example $\operatorname{diag}(2,3)$ with mean $\ln(\sqrt{13}/6)$.

Corollary R0 (prices are lower semicontinuous at finite places). For a family $s\mapsto Z(s)$ with entries in $\mathcal O_K[s]$, $t\in\mathcal O_K$ with $Z(t)\ne0$, and $c\log p>\sum_\infty n_v\log F_v(Z(t))$: $H(Z(t))\le\liminf_mH(Z(t+p^{\lceil cm\rceil}))$. Use $Z_m=Z(t+p^{\lceil cm\rceil})^{\otimes m}$ and product addition.

Corollary R1 (filter). On the $3\times4$ rectangle over $\mathbb Q(i)$, every `ColdPrice` $H$ with `height` and the wire value $H(T_1)=10\ln2$ satisfies $\liminf_{m\to\infty}H(T_{1+3^m})\ge10\ln2$. This is R0 with $Z(s)=T_s$, $t=1$, $p=3$, $c=1$: the entries of $T_1^{\otimes m}-T_{1+3^m}^{\otimes m}$ are $1-(1+3^m)^k\in3^m\mathbb Z$, and $\sum_\infty n_v\log F_v(T_1)=\ln2<\ln3$. The same holds for any integral $s_m\equiv1\bmod3^m$.

Corollary R2 (break). $\Xi$ is not a `ColdPrice` with `height` over $\mathbb Q(i)$. If product addition fails, it is not a `ColdPrice`. If it holds, R1 applies because $\Xi(T_1)=10\ln2$ by §1.1(c), and gives $\liminf_m\Xi(T_{1+3^m})\ge10\ln2$, against §1.2(ii) since $|1+3^m|\to\infty$. By the kernel-verified equivalence of the endpoint, a `ColdPrice` failing `height` fails ArchOnly as well, so this is the exact failure mode of $\Xi$ as a standalone candidate with ArchOnly.

### 1.4 Row 19: the geometric-mean cell decoder · [theorem | unchecked | universal] · exec: false

Let $F$ be a field, $A,C\subset F$ finite, $\varnothing\ne K\subseteq A\times C$ and $\nu:C\to\iota$ any map. For $(x,z)\in K$ put $D(x,z)=\#\{\nu(w):(y,w)\in K,\ yw=xz\}$ and $c(x,z)=\#\{(y,w)\in K:\nu(w)=\nu(z),\ yw=xz\}$, the load of the cell of `cell ν` through $(x,z)$. Then, in natural numbers,
$$\#\{xz:(x,z)\in K\}^{\#K}\cdot\prod_{(x,z)\in K}D(x,z)\cdot c(x,z)\ \ge\ (\#K)^{\#K},\qquad\text{that is}\qquad\#\{xz:(x,z)\in K\}\ \ge\ \frac{\#K}{\operatorname{GM}_K(D)\cdot\operatorname{GM}_K(c)}.$$
Proof. Fix a product value $u$ with fibre size $m$ and cell loads $c_\alpha$ over the $D_u$ labels present, $\sum_\alpha c_\alpha=m$. Weighted AM–GM gives $\prod_\alpha(m/c_\alpha)^{c_\alpha}\le D_u^m$, so $m^m\le\prod_{\text{fibre}}D\cdot c$. With $U$ product values and $\sum_um_u=\#K=n$, weighted AM–GM again gives $\prod_u(n/m_u)^{m_u}\le U^n$. Multiply. ∎
For $(X,Z)$ uniform on $K$ this is the chain rule $\log\#K=H(XZ)+H(\nu(Z)\mid XZ)+H(X,Z\mid XZ,\nu(Z))$ with each term bounded by a logarithmic mean. The conditioning is on the product value. That is why the cell must be keyed on the pair $(\nu w,yw)$, and why a budget depending on $z$ alone cannot replace it.

Consequences.
1. The audited counting decoder is the sup-norm shadow: if every cell has load $\le k$ and every fibre meets $\le P$ labels, the right side is $\ge\#K/(Pk)$. No pair deletion is needed when heavy cells carry little logarithmic mass.
2. Equality holds iff all fibres have equal size and each fibre splits evenly over its labels. With $K$ a section of the product map the bound is exact. The decode step loses only the Jensen gap, so all remaining difficulty of `ThreeSets` is the supply of $(K,\nu)$ with small mean $\log(D\cdot c)$ on a large $K$.
3. Tail form. If cells of load $>k$ carry a fraction $\tau$ of $K$ and no load exceeds $N$, then $\operatorname{GM}_K(c)\le kN^\tau$.

Targeted checks · exec: true (`gm_decoder.py`). Boundary and non-vacuity instances, all with $K=A\times C$. The `Row19.Supply` refuter $A=(N^2+1)+\{1..N\}$, $C=A^{-1}$, $\nu$ constant, $N=60$: 3541 products against the bound 3362.5. The `compatibleBin_K` refuter $C=A$ of the same shape: 1830 against 1820.9. The two-base padded `decode_bad` refuter at $N=96$: 8746 against 8270.5. A geometric progression with $\nu=\mathrm{id}$, $N=60$: 119 against 98.9, where the label factor carries everything. Equality occurs on random small instances. Dropping the label factor gives a false bound on the geometric progression, and dropping the cell factor gives a false bound on $A=C=\{1..60\}$.

### 1.5 Crossing cuts do not commute · [counterexample | unchecked | finite_test] · exec: true

For three qubit legs $a,b,d$ and $n=3$ copies, the Schur–Weyl isotypic projectors of the pair $ab$ and of the pair $ad$ do not commute. $\|[P^{ab}_\mu,P^{ad}_\nu]\|_F$ is $2.449$ or $2.828$ for eight of the nine pairs of partitions of 3 and $0$ for $\mu=\nu=(2,1)$, while the compatible control $[P^{ab}_\mu,P^a_\lambda]$ vanishes to $2\cdot10^{-17}$ (`sw_commutator.py`). Spectra of two crossing cuts therefore have no joint isotypic support, unlike the laminar case behind $\Phi_\theta$. Scope: this one format.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 Numerics for $\Xi$ on four legs · NUMERIC · exec: true (`crofton_price.py`, `scaling_family.py`)

Local optimizer (L-BFGS on complex leg operators, structured and random starts). Agreement of all starts is evidence and not a certificate of the global supremum. Rectangle $a=(0,0)$, $b=(4,0)$, $c=(4,3)$, $d=(0,3)$ unless stated.

| Instance | Reference value | Best found | Difference |
|---|---:|---:|---:|
| Two crossed binary wires (control) | $10\ln2=6.931471805599$ | 6.931471805599 | $9\cdot10^{-16}$ |
| Falsifier F1: binary wire on $ac$ block-summed with a pure tensor | $7\ln(1+2^{5/7})=6.797230597308$ | 6.797230597308 | $9\cdot10^{-16}$ |
| Same instance, rank-sum rival $5\ln3+2\ln2$ | 6.879355804460 | n/a | rival is 0.0821 too high |
| Wire on $ac$ block-summed with wire on $bd$ | $12\ln2=8.317766166719$ | 8.317766166719 | $-2\cdot10^{-15}$ |
| Four-qubit $W$ | $4h(1/4)+3\ln2=4.328782120155$ | 4.328782120155 | below $10^{-14}$ |
| $W\otimes W$ against twice the single value | 8.657564240310 | 8.657564240310 | below $10^{-14}$ |
| Two random real $2^4$ tensors, block sum, quadrilateral $(0,0),(5,0),(6,4),(1,2)$ | 12.966625553470 | 12.966625553469 | $-1\cdot10^{-12}$ |
| Same pair, tensor product | 14.325981243456 | 14.325981243455 | $-8\cdot10^{-13}$ |
| $T_s$ at $s=(\sqrt2-1)+i\sqrt{2\sqrt2-2}$ and at its conjugate $-4.611581$ | $10\ln2$ iff $\lvert s\rvert=1$ | 6.931471805599 and 5.919115014356 | place gap 1.0124 |
| Falsifier F2: $T_s$ at $s=4,10,28$, the values $1+3^m$ | limit $10\ln2$ required by R1 | 5.935376, 5.895399, 5.893818 | short by at least 0.996 |
| $T_s\otimes T_s$ at $\lvert s\rvert^2=10$ and at $s=-4.611581$ | twice the single value | 11.975518549087 and 11.838230028710 | $-1\cdot10^{-12}$ each |

The diagonal subfamily $\psi=\sum_{i,j}\sqrt{P_{ij}}\cdot e_ie_je_ie_j$ with $P_{ij}\propto x_iy_j|M_{ij}|^2$ turns $\Xi$ into the classical functional $G(P)=2H(\text{rows})+2H(\text{columns})+3H(P)$ on the scaling family of $|M|^2$. Its supremum equals the full numeric value at every tested $s$, equals $7\ln2+3h(1/(1+|s|^2))$ for $|s|^2\le4$, and tends to the three-cell value $5.89378$ as $|s|\to\infty$. It is additive over two and three copies to $4\cdot10^{-14}$ for $|s|^2\in\{1,1.5,2,4,10,50\}$. At $|s|^2=10^3$ the three-copy run under-converged (a deficit, no excess).

### 2.2 Missing lemmas for the formal side · CONDITIONAL

* Upper block law, $\Xi(\bigoplus_jT_j)\le w\log\sum_je^{\Xi(T_j)/w}$ on four legs. Missing lemma: for leg operators that mix the blocks, the two pair entropies cannot exceed the block-diagonal optimum. Smallest gate: a proof for two blocks of binary format on a convex quadrilateral, or one counterexample from a global optimizer.
* Sub-additivity, $\Xi(T\otimes T')\le\Xi(T)+\Xi(T')$. Missing lemma: an additivity theorem for a functional with two overlapping pair marginals. The chain rule already fails in the diagonal subfamily, because the marginal on one copy of a scaling family of $K_1\otimes K_2$ leaves the scaling family of $K_1$. Smallest gate: additivity of $G$ over scaling families of $2\times2$ kernels.
* Neither lemma would restore the arithmetic side (§1.3).

### 2.3 At most three legs · CONDITIONAL (literature recalled, not re-derived here)

On a triangle the half-measures are $m_i=w-d_{jk}$, and $\Xi=w\log F^\theta$ with $\theta_i=m_i/w$, where $F^\theta$ is the quantum functional of Christandl, Vrana and Zuiddam. Their theorem (monotone, multiplicative, additive, determined by the moment polytope) would give both missing laws of §2.2 and independence of the embedding for at most three legs. The soft block law with exponent $1/w$ is exactly additivity of $e^{\Xi/w}$. For collinear legs $0,\theta,1$ the weights are $(\theta,0,1-\theta)$, and $\Xi$ agrees with $\log\Phi_\theta$ of CP-W1-199 on block sums of full blocks, where both give $\log\sum_ia_i^\theta b_i^{1-\theta}$. Missing: a checked citation and the identification on all tensors.

## 3. HUNCHES & UNEXPLORED BRIDGES

* HUNCH · support hull, the escape. The break enters only through a modulus of the support. The supports of F1, of the wire block sum and of $W$ are affinely independent in $\bigoplus_i\mathbb Z^{X_i}$, so the diagonal torus reaches every state on them. The grid support of $T_s$ has one affine relation, whose cokernel carries $\kappa$, and the crossed wires sit at its optimal value. Proposed algebraic replacement: $\zeta_L(T)=\inf_g\sup\{\sum_cm_cS_c(\psi):\operatorname{supp}\psi\subseteq\operatorname{supp}(gT)\}$, with $g$ a change of basis at each leg. It is invariant under field automorphisms. In the standard basis it gives $10\ln2$ on every $T_s$ with $s\ne0$ and equals $\Xi$ on F1, on the wire block sum and on $W$. Untested: the infimum over bases, both formal laws, and Lemma R.
* HUNCH · why crossing is hard. For laminar cuts the isotypic projectors commute and the price is a supremum over a moment polytope. For crossing cuts they do not (§1.5), pair spectra over a product-group orbit are not a moment polytope, and continuous moduli leak into the entropies. A sequential isotypic support (nonvanishing of $P^{ad}_\nu P^{ab}_\mu T^{\otimes n}$) is algebraic by construction and may be the same object as $\zeta$.
* HUNCH · dictionary between Row 19 and Wall 1. Element-keyed budgets correspond to one-leg entropies, which price only star metrics (§1.1(h)). The pair-keyed cell corresponds to the crossing-pair entropy $H(I,J)$, which is what the non-tree part $m_{ab|cd}+m_{ad|bc}$ multiplies. The barrier of the Row 19 audit and the failure of rank sums on the rectangle would then be one statement in two languages.
* HUNCH · Wall 2 as a sector statement. With unit vectors $\hat a_p\propto(a_{p^j}p^{-j/2})_{j\ge0}$, the Euler factor in (D) is the overlap $\langle\hat a_p,\hat b_p\rangle$, and $1-\langle\hat a_p,\hat b_p\rangle=\tfrac12(a_p-b_p)^2/p+O(p^{-2})$. So (B) is the criterion that $\bigotimes_p\hat a_p$ and $\bigotimes_p\hat b_p$ lie in one sector of the incomplete infinite tensor product (Kakutani, von Neumann), and the limit density is the overlap of two product states. A density-zero set of central sign flips with divergent $\sum a_p^2/p$ moves the vector to an orthogonal sector and keeps every local factor. Prediction to test: no invariant built from finitely many local factors, or from local norms alone, detects the sector, so a proof of a nonzero signed limit must handle one global vector, as the endpoint's level projections do.
* HUNCH · Wall 3. Duel 1 has the shape of statement F for the two-leg rank price of the evaluation tensor of sections against grid points. The rank loss $(2m/n)^r$ after reduction is the price gap, and the determinant of vanishing order $\ge R/2$ is the single integral test at all places. The open projected count (P) asks for a lower bound on the price of a restriction, the direction in which monotonicity gives nothing. That would explain why (P) is a separate wall.
* HUNCH · Row 31. Lemma R holds for all large $m$ with a threshold depending on $(T,\delta)$. A computable threshold is a datum bound of the kind `PersistentLast` asks for, and `Moving.no_uniform` says it cannot be uniform in the datum.
* HUNCH · abc rows. Over function fields the Wronskian matrix of $(a,b)$ is within $p^{k-1}$ of rank one at each $p^k\parallel abc$, and Mason–Stothers is statement F for the rank price of that $2\times2$ tensor. Over number fields no such carrier tensor is known. The price formalism names what is missing and does not supply it.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

* `GAP | falsifier | escape` · [counterexample | unchecked | class].
  * GAP: $\Xi$ sees the archimedean size of the cross-ratio modulus, so it is not rigid under changes that are small at a finite place.
  * Falsifier F2: $T_{1+3^m}$ against the crossed wires $T_1$ on the $3\times4$ rectangle over $\mathbb Q(i)$, rate $-\ln3$ at the place above 3 against $\ln2$ at infinity (§1.3 R2, numbers in §2.1).
  * Escape: keep the Crofton weights and the entropy, and replace the orbit at one place by an algebraic hull (§3, first two entries).
  * Scope: single-place entropic suprema over the leg-local orbit, on layouts with two crossing cuts. Not refuted: the kernel-verified price, the three-leg functional, CP-W1-199. The regularization $\lim_n\Xi(T^{\otimes n})/n$ escapes only if $\Xi$ is strictly super-additive on $T_s$ with regularized values tending to $10\ln2$ along $1+3^m$. The two-copy runs of §2.1 show additivity to $10^{-12}$.
* Falsifier F1 did not break the candidate: the rectangle block instance returned $7\ln(1+2^{5/7})$ to $10^{-15}$, strictly below the rank-sum rival.
* [counterexample | unchecked | class] Averaging or maximizing $\Xi$ over the archimedean places does not repair it. If the block law holds at each place, the mean exceeds and the maximum falls below the block-law value whenever two blocks prefer different places (strict convexity of log-sum-exp), and neither operation changes $\Xi(T_{1+3^m})$ over $\mathbb Q(i)$.
* [counterexample | unchecked | class] The uniform-measure entropic form of `ThreeSets` is false for $n\ge4$. For $A=B=C$ the union of an arithmetic and a geometric progression of $N/2$ terms each, $H(X+Y)$ and $H(XZ)$ are both $\tfrac74\log N+O(1)<(2-\tfrac1{n+1})\log N$, while the set statement holds there. Entropy must be taken on a chosen set of pairs, as in §1.4.
* [counterexample | unchecked | instance] The closed form $7\ln2+3h(1/(1+|s|^2))$ for $\Xi(T_s)$ fails at $|s|^2=10$ (5.7659 against 5.9878). The optimizer leaves the symmetric point.
* Errata rows for the entries above are proposed here and not written, because this seat may not edit `attacks/wave-20/ACTIVE_ERRATA.md`.

## 5. DO-NOT-REDO & KILL CRITERIA

* Do not retry single-place entropic suprema over leg-local orbits as arithmetic prices on crossing layouts (R2). Do not retry fixed sums of log cut ranks (endpoint, rectangle).
* IF a candidate price $H$ has $H(T_{1+3^m})\le10\ln2-\delta$ on the rectangle for infinitely many $m$, THEN it fails `height`. Run this before any block-law work.
* IF a candidate misses $7\ln(1+2^{5/7})$ on falsifier F1, THEN discard the formula (endpoint criterion, kept).
* IF the infimum over bases lowers $\zeta$ below $7\ln(1+2^{5/7})$ on F1 or below $10\ln2$ on $T_1$, THEN discard the support hull. IF $\zeta(W\otimes W)>2\zeta(W)$, THEN it is not additive and is discarded.
* IF a global optimizer finds $\Xi(T\otimes T')>\Xi(T)+\Xi(T')$ or a block sum above the block law, THEN §2.2 closes negatively and only §1.1 remains of the formal side.
* IF a Row 19 supply statement uses a budget depending on $z$ alone, THEN test it on $C=A^{-1}$ first (audit) and restate it with the means of §1.4.

## 6. Gate D and the all-41 structural map

Reading. Statement F of the Wall 1 endpoint is the common shape: an integral object cannot be approached at a set of places, at total rate beyond its archimedean size, by objects that are cheaper for an additive, restriction-monotone price with a soft block law. A row "would follow in shape" if it is F for a named carrier and price. Printed towers and Ackermann constants are never covered by this reading. From the object as it stands after §1.3, **no file follows**.

| Group | Rows | Carrier and price that would be needed | Status of the reading |
|---|---|---|---|
| Approximation at places | 15, 16, 18 | Linear forms with the laminar flag price of CP-W1-199 | Shape matches F for two compatible cuts. Printed constants and the `singleBound` comparison are open |
| Recurrences, unit and few-term equations | 21, 22, 23, 27, 31, 32 | As above, plus an effective threshold in Lemma R | 27 and 31 are paper-closed by other routes. The effective threshold is the `PersistentLast` datum bound |
| Multiplicity-one counts | 01, 02, 03, 05, 24, 30, 33, 34, 39 | A carrier tensor whose cheap approximations at $p$ have rate $(v_p-1)\log p$ | Carrier missing over number fields (§3, abc rows). Nothing follows |
| Points on curves and cosets | 11, 12, 13, 14, 26, 37, 38 | The same carrier on a curve or on a subvariety of an abelian variety | Nothing follows |
| Abelian varieties and Galois images | 17, 25, 28, 29, 35 | Evaluation tensor of sections at grid points with the two-leg rank price | Duel 1 has the shape for one component. (P), class and uniformity inputs are open |
| Higher dimension, unlikely intersections | 06, 07, 08, 36, 40, 41 | Unknown | Nothing follows |
| L-functions and counts | 04, 09, 10, 20 | A vector in an infinite tensor product and its sector, not a price | 20 is kernel-closed in Gate C. The sector reading is a hunch |
| Sum–product | 19 | A distribution on pairs $K\subseteq A\times C$ with the chain rule | Decoder exact (§1.4). Supply of $(K,\nu)$ open |

Exact structural gap to Gate D (0/6 anchors, 0/41 files).
1. No standalone price. Two requirements are now separated by explicit tests. The soft block law on two crossing cuts is F1, passed by $\Xi$ and failed by rank sums. Place-wise rigidity is R1, passed by rank sums and failed by $\Xi$. No explicit functional is known to pass both. The kernel-verified price passes both through a compactness construction in trusted imports, which Gate D excludes.
2. No carrier. For 22 of the 41 rows (groups three, four and six) the reading names no tensor, and for the five rows of group five it names one for a single component only.
3. Constants. Every archive file prints explicit towers or Ackermann values, which the price reading does not address even where the shape matches.

Single next theorem, to dual-test and then formalize (`Modulus.rigid`). For `H := W1.crossingPrice` over $\mathbb Q(i)$ on the $3\times4$ rectangle, with $T_s(i,j,k,l)=[i=k][j=l]\cdot s^{[i\ne j]}$ on $\{0,1\}^4$: for every $\delta>0$ and all large $m$, $H(T_{1+3^m})>10\ln2-\delta$. The inputs are kernel-verified roots only (Selected or `height`, `W1.wires` with binary alphabets, product addition). It is a Gate C lineage statement and moves no gate. Its value is that it turns R1 into a machine-checked filter for every standalone candidate, and it is the cheapest independent check of this report, since a cross-family reader can re-derive Lemma R from lines 21–23 of the endpoint in one page. Second in line: the natural-number form of §1.4, which needs no imports.

## 7. Reading scope, custody and anti-Goodhart note

* Read in full: the schema, the five wave-23 endpoints, CP-W1-199 and 29 archive files. Read as declaration skeleton plus closing block: `VojtaConjecture`, `HeightConjecture`. Read only in part (closing statement blocks): `BogomolovMiyaokaYau`, `LangSilvermanConjecture`, `SharpMordellConjecture`, `BombieriLangConjecture`, `BombieriLangHeights`, `BombieriLangHypersurface`, `ShafarevichVarieties`, `ZilberPinkConjecture`, `ZilberPinkHeights`, `EffectiveFaltingsCosets`. Section 6 therefore rests on the ledger rows for those twelve files.
* Display filter. All ledger and report reads went through a line filter for protected benchmark material. It hid ledger lines 55 and 59 and line 84 of the Row 31 report. Nothing from them is used.
* Off-list file. `attacks/wave-23/fable_e5r3_brief_draft.md` was copied to scratch by a batch command and never opened or displayed.
* Not done: no `private-archive` directory was listed or read, no subagent, no AWS, no commit or push, no edit of an existing file, no deletion. No lab log other than CP-W1-199 was read.
* Scratch verifiers, in the agent scratch directory `fable52-w23-dream-e5r3/build`, numpy only, not deliverables. SHA-256: `crofton_price.py` `57c87b0f66e23ae0e16388de8ad018b69d619fbb1961cd631808afe4dba9a675`, `scaling_family.py` `7d7dce47e5c06bb4f487c87b97e0fdac9019155c9cbab2f02ed899a32c568054`, `gm_decoder.py` `ebea23a854a42591c4e6eea760571d4e602f3c2d632f8274b016c44d2b6e98d9`, `sw_commutator.py` `65340f815293533f651dceb93594679ed052758d92cd715d7476e8f95adea8d4`.
* Anti-Goodhart. The checks are boundary and non-vacuity tests: one control with a known value, the endpoint's own block instance, the three refuters of the audited Row 19 interface, an exact conjugate pair for place dependence, and one mutation per factor of §1.4. Start counts only bound what a local optimizer can claim. No count is offered as proof strength.

### Completion record v2

For the self-digest, replace only the report's 64 digest digits below with ASCII zeros and hash the full UTF-8 file including the final LF. The handback supplies the literal SHA-256.

```yaml
completion_record:
  proved: "[theorem | unchecked | universal] Formal laws of the Crofton-von Neumann price: wires, labels, movement, restriction, lower block law, super-additivity. [theorem | unchecked | class] On the modulus family the price equals the rank bound iff |s| = 1, so it depends on the embedding. [implication | unchecked | class] Lemma R: height forces liminf H(T_{1+3^m}) >= 10 ln 2 on the 3x4 rectangle, hence this price is not a ColdPrice with height. [theorem | unchecked | universal] Row 19 geometric-mean cell decoder in natural numbers."
  open_assumptions: "Upper block law and sub-additivity on four legs have numeric evidence only, from a local optimizer. The three-leg identification rests on recalled literature. Lemma R uses the endpoint's prose reading of H.height. Promotion gate: independent audit of sections 1.2 to 1.4."
  hunches: "Support hull as algebraic escape. Non-commuting isotypic projectors as the root of the crossing wall. Row 19 element and pair keys as one-leg and pair entropies. Wall 2 criterion (B) as a sector criterion. Duel 1 as statement F for an evaluation tensor. Effective threshold in Lemma R as the Row 31 datum bound. Missing carrier tensor for abc rows."
  refuted: "[counterexample | unchecked | class] Single-place entropic suprema over leg-local orbits as arithmetic prices on crossing layouts, by T_{1+3^m} against crossed wires. Mean or maximum over places as a repair. Uniform-measure entropic ThreeSets for n >= 4. Symmetric closed form for the modulus family at |s|^2 = 10."
  do_not_redo: "IF H(T_{1+3^m}) <= 10 ln 2 - delta infinitely often THEN the candidate fails height. IF a candidate misses 7 ln(1+2^(5/7)) on the rectangle block instance THEN discard it. IF a Row 19 budget depends on z alone THEN test C = A^-1 first."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "HIGH — pending audit. A benchmark pair (block instance F1, modulus rigidity R1) separates the two natural classes of standalone prices and eliminates the single-place entropic class."
  audit_needed: "Section 1.2 (Kempf-Ness and invariant-ratio steps), section 1.3 (reading of H.height and normalization at p), section 1.4 (both AM-GM steps and the equality case), and a global-optimizer rerun of section 2.1."
  next_attack: "Dual-test, then formalize, Modulus.rigid for W1.crossingPrice on the 3x4 rectangle over Q(i)."
  deliverables_sha256:
    report: "attacks/wave-23/fable52_w23_track2_dreaming_e5r3.md 00e1e9a7e6535af2690fde924d3c829f890163fde477a2ba8a3ddb9e265cc493"
    verifier: "none in repository. Scratch scripts are bound by SHA-256 in section 7."
    inbox: "none"
```
