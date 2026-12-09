# The dyadic denominator of the selected Frey quotient

**Wave 2, Local Proof Brief 1 · Astra · 9 December 2026**

[computed] For $A=8,16,32,64,128$, the exact values of $v_2(m_f)$ are **2, 7, 9, 13, 13**. At $A=128$ the odd part is **45**. At $A=64$ two integral calculations on the newspace give denominators of **16** on new homology and **32** on integral Fourier expansions. At level 42 two principally polarized integral models of the same rational Hecke space, with the same selected elliptic curve and identical lattices at every odd prime, have projector denominators **4 and 1**. This proves the structural-separation alternative of the brief. The linear upper bound for classical modular degrees on an infinite dyadic family remains open. [B21](../../wiki/pages/10-verified-building-blocks.md#L143-L149) · [Local proof brief](../../wiki/pages/12-stage-b-plan-review.md#L33-L37) · [Exact verifier](../checks/brief1_frey_dyadic_astra_check.py) · [Integral basis appendix, compressed JSON](brief1_frey_dyadic_astra_bases.json.gz)

## 1. The measured quotients

Write $A=2^k,\ k\ge3$, $y_A=(A^2-1,1,A^2)$, and $N=2\operatorname{rad}(A^2-1)$. The conductor and the parameter occupy different columns. Let $H=H_1(X_0(N)(\mathbb C),\mathbb Z)$, $F=H\cap V_f$ for the rational two-dimensional eigenspace, and $K=H\cap V_{\rm new}$. The two primitive dual eigenvectors give a surjection $Q:H\to\mathbb Z^2$. The group in the old column is $\mathbb Z^2/QK$. The group in the new column is $QK/QF$. An entry $(a,b)$ means $\mathbb Z/a\oplus\mathbb Z/b$, including trivial factors. The first four rows give the full groups. The starred entries give their complete 2-primary parts.

| $A$ | $N$ | $\mathrm{rk}\,H$ | $\mathrm{rk}\,K$ | Old | New | $m_f=r_f$ | $v_2(m_f)$ | Odd part | Field of $f,E_{\rm opt}$ |
|---:|---:|---:|---:|---|---|---:|---:|---:|---|
| 8 | 42 | 10 | 2 | (4,4) | (1,1) | 4 | 2 | 1 | $\mathbb Q$ |
| 16 | 510 | 202 | 18 | (32,64) | (2,4) | 128 | 7 | 1 | $\mathbb Q$ |
| 32 | 2046 | 754 | 98 | (96,384) | (4,16) | 1536 | 9 | 3 | $\mathbb Q$ |
| 64 | 2730 | 1314 | 94 | (512,2048) | (4,16) | 8192 | 13 | 1 | $\mathbb Q$ |
| 128 | 32766 | 11250 | 1762 | (32,128)* | (64,256)* | 368640 | 13 | $45=3^2\cdot5$ | $\mathbb Q$ |

In particular the odd factor 3 at $A=32$ belongs entirely to the old column. At $A=128$ the *whole* projector quotient is $(\mathbb Z/368640)^2$. The allocation of its odd part between the two columns was not computed. The two rows with dyadic exponent 13 have quite different intermediate groups. [Wave 1 degrees through $A=64$](../wave-01/front2_fable.md#L143-L154) · [Modular-symbol algorithm](../wave-01/front2_fable.md#L322-L327)

**Filtration theorem.** Write $B$ for a matrix of columns forming a basis of $F$. In compatible primitive bases $QB=mI_2$, where $m=m_f$. Then
$$
 e_f=\frac{BQ}{m},\qquad
 0\longrightarrow QK/m\mathbb Z^2\longrightarrow
 (\mathbb Z/m)^2\longrightarrow \mathbb Z^2/QK\longrightarrow0 .
$$
If the last group has elementary invariant factors $d_1\mid d_2$, then $d_2\mid m$ and the first has factors $(m/d_2,m/d_1)$. Thus the dyadic losses in the two directions pair in reverse order. At level 510 these are $5+2=6+1=7$. The middle group is exactly $(\mathbb Z/128)^2$.

*Proof.* The optimal quotient $q:J_0(N)\to E_{\rm opt}$ is surjective on integral homology because its kernel is connected. Its adjoint is a primitive embedding and $q q^\vee=[m]$ under the principal polarizations. Its rational image is $V_f$, which identifies the primitive primal and dual lattices above. Equivalently $e_fH$ is the symplectic dual of $F$. The chosen bases represent $q$ and $q^\vee$ up to unimodular changes. Apply $Q$ to $F\subset K\subset H$. Diagonalizing the inclusion $QK\subset\mathbb Z^2$ preserves $m\mathbb Z^2$ and proves the factors. In particular the old group is $H/(K+\ker Q)$. This records exactly the part of old–new gluing visible to this branch.

## 2. Integral Fourier expansions give a second decomposition

Let $L$ be the weight-two cusp forms at level $N$ with integral Fourier coefficients. Set $L_n=L\cap S_{\rm new}$ and $L_w=L_n\cap S_{\rm new}^{(w_p(f))_{p\mid N}}$, with each intersection taken inside the rational space. For $L'$ among these lattices define $r(L')$ by $e_f L'=r(L')^{-1}\mathbb Z f$. Put $r_n=r(L_n)$, $r_w=r(L_w)$. For a rational newform $r(L)$ is the ordinary cyclic congruence number $r_f$. The theorem of Agashe–Ribet–Stein gives $v_\ell(r_f)=v_\ell(m_f)$ for every $\ell$ with $\ell^2\nmid N$. This includes $\ell=2$ at all five levels, hence $r_f=m_f$. Its hypotheses do not require irreducibility of $E[2]$. [Agashe–Ribet–Stein, Theorem 2.2](https://wstein.org/papers/ars-congruence/current.pdf)

| $A$ | Sturm bound | Signed new dimension | $m_f/r_n$, old contribution | $r_n$, all new congruences | $r_w$, same signs | $h_n=\exp(QK/QF)$ | $r_n/h_n$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 16 | 1 | 4 | 1 | 1 | 1 | 1 |
| 16 | 216 | 1 | 32 | 4 | 1 | 4 | 1 |
| 32 | 768 | 2 | 96 | 16 | 2 | 16 | 1 |
| 64 | 1344 | 2 | 256 | 32 | 8 | 16 | 2 |

In the scalar Fourier filtration, the old, different-sign new, and same-sign new dyadic exponents are respectively $(2,0,0),(5,2,0),(5,3,1),(8,2,3)$. In the comparison $m_f=(m_f/r_n)h_n(r_n/h_n)$, the three exponents are $(2,0,0),(5,2,0),(5,4,0),(8,4,1)$. The last **one bit** at $N=2730$ measures the gap between preserving integral new homology and belonging to the restricted integral Hecke order. Both primitive homology eigenlattices are already saturated there. The Manin constant contributes zero bits.

*Sturm certificate.* In a rational PARI newspace basis $g_j$, take the matrix $C=(a_i(g_j))$ through $i=\lfloor[\mathrm{SL}_2(\mathbb Z):\Gamma_0(N)]/6\rfloor$, including $i=1$. The constant row is zero. The script checks $Cf$ against the point-count coefficients of the elliptic curve in these coordinates. By bounded denominators and Sturm's congruence theorem, $Cx$ integral characterizes the integral Fourier forms in this space. Indeed a least common denominator with a prime factor would give a nonzero reduction with every coefficient through the bound zero. Therefore $L_n$ in these coordinates is the dual of the row lattice $R$ of $C$. The unique left Hecke eigenrow $b$ with $b(f)=1$ extracts the coefficient of $f$. Thus $r_n$ is the least $r>0$ with $rb\in R$. Column Hermite form of $C^t$ computes it. Restricting both $C$ and $b$ to the common $U_p=a_p(f)$ chamber and repeating computes $r_w$. This recomputes the integral lattice after restriction. [PARI exact modular-form routines](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Modular_forms.html) · [Fourier-lattice computation](../checks/brief1_frey_dyadic_astra_check.py#L201-L236)

The same least $r_n$ clears $e_f$ in the image of the Hecke algebra on the rational newspace. Indeed $a_1(T_i g)=a_i(g)$, and the map from an operator to its $a_1$-functional is injective there by the normalized eigenbasis. Therefore $r_n e_f$ preserves integral new homology, so $h_n\mid r_n\mid m_f$. At $A=128$, $v_2(h_n)=8$, and the exact five remaining bits satisfy
$$
 v_2(r_n/h_n)=t,\qquad v_2(m_f/r_n)=5-t,\qquad 0\le t\le5 .
$$
The separate Fourier value $r_n$ at this extension level remains unmeasured.

**Individual companions.** At $2046$ the other member of the two-dimensional signed newspace is $2046{\rm f}1=[1,1,1,-97,-241]$. At $2730$ it is $2730{\rm w}1=[1,1,1,-375,2637]$. Their conductors and bad eigenvalues agree with those of $2046{\rm g}1$ and $2730{\rm v}1$, respectively. Subtract the two integral $q$-expansions through the Sturm bound. The gcds are 2 and 8. At 2046 the coefficients at 7 are 0 and 2. At 2730 the coefficients at 11 are 4 and $-4$. These witnesses and Sturm prove the exact congruence depths. [Cremona integral models](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allcurves/allcurves.00000-09999)

**An infinite sub-bound.** On the newspace $W_p=-U_p$ is integral. Put $P_w=2^{-\omega(N)}\prod_{p\mid N}(1+w_pW_p)$. It projects onto the signed space and $e_fP_w=e_f$. Consequently $L_w\subset P_w L_n\subset 2^{-\omega(N)}L_w$. Applying $e_f$ proves
$$
             r_w\mid r_n\mid 2^{\omega(N)}r_w,\qquad
 v_2(r_n/r_w)\log2\le\omega(N)\log2\le\log N .
$$
This controls the entire change of Atkin–Lehner signs for every $k\ge3$.

## 3. Good-prime Eisenstein depth and bad-prime data

A Frey equation before minimization is $y^2=x(x+1)(x+A^2)$. The tangent $y=(A+1)x$ cuts out $x(x-A)^2=0$, so twice $(A,A(A+1))$ is $(0,0)$. Together with $(-1,0)$ this gives a rational subgroup $\mathbb Z/4\oplus\mathbb Z/2$. Reduction at every odd good prime $\ell$ injects this subgroup, hence $a_\ell(f)\equiv1+\ell\bmod8$. For the five rows the witnesses $\ell=5,7,5,11,5$, respectively, all give $\ell+1-a_\ell=8$. The exact uniform good-prime Eisenstein trace depth is **three in every row**. It coexists with four distinct modular-degree exponents. At a bad prime $a_p=\pm1$ reduces to 1 modulo 2. The Frey model has full rational 2-torsion. On the optimal model the residual semisimplification is still $1\oplus1$, while the actual mod-2 extension may change under a 2-isogeny. The homology calculation is cuspidal, and the trace congruence supplies no independent multiplicative factor of $m_f$.

The minimal equations used below are
$$
 E_A=[1,A^2/4,0,A^2/16,0],\qquad
 G_A=[1,-A^2/8,0,A^4/256,0].
$$
Their discriminants are $2^{-8}A^4(A^2-1)^2$ and $2^{-16}A^8(1-A^2)$. The invariant $c_4$ is a unit at every prime dividing the discriminant in these cases. At a multiplicative prime write $c_p^{\rm geom}=v_p(\Delta_{\min})=|\Phi_p(\overline{\mathbb F}_p)|$. The rational Tamagawa number is $c_p^{\rm geom}$ in the split case and $\gcd(2,c_p^{\rm geom})$ in the nonsplit case. The sign column below gives $a_p$, with $+1$ denoting split. All component vectors use the displayed prime order.

| $A$ | Primes | $a_p$ | $c^{\rm geom}(E_A)$ | $c^{\rm geom}(G_A)$ | Rational Tamagawa numbers of $E_A$ | Classical optimal $G_A$ |
|---:|---|---|---|---|---|---|
| 8 | 2,3,7 | +,−,− | 4,4,2 | 8,2,1 | 4,2,2 | 42a1 |
| 16 | 2,3,5,17 | +,−,+,+ | 8,2,2,2 | 16,1,1,1 | 8,2,2,2 | 510e1 |
| 32 | 2,3,11,31 | +,−,−,− | 12,2,2,2 | 24,1,1,1 | 12,2,2,2 | 2046g1 |
| 64 | 2,3,5,7,13 | +,−,+,−,+ | 16,4,2,2,2 | 32,2,1,1,1 | 16,2,2,2,2 | 2730v1 |
| 128 | 2,3,43,127 | +,−,−,− | 20,2,2,2 | 40,1,1,1 | 20,2,2,2 | 32766i1 |

For $G_A$ in these five rows its rational and geometric component orders agree. At nonsplit multiplicative reduction Frobenius acts by negation on the geometric cyclic group. All components are defined over the quadratic residue-field extension, and already over the residue field for group order at most two. Optimality is identified using Cremona's tables. The verifier checks the exact $c_4,c_6,\Delta$ against each listed optimal equation. The equations themselves determine the signs and both component counts. [Optimality records through 9999](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/opt_man/opt_man.00000-09999) · [Level 32766, row 18667](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/opt_man/opt_man.30000-39999#L18667)

Quotienting by $(-1,0)$ gives $G_A$. Translate the root to zero. Vélu's degree-two formula sends $x(x^2+(A^2-2)x-(A^2-1))$ to $x(x^2+(4-2A^2)x+A^4)$. The changes to minimal coordinates have scales 2 and 4, respectively. The normalized Vélu map preserves the unscaled differential. It therefore pulls the minimal differential back by 2, and the dual $G_A\to E_A$ pulls it back by 1, up to sign. This proves $\operatorname{Area}(E_A)/\operatorname{Area}(G_A)=1/2$ for these five models. Semistable optimality gives classical Manin constant $1$ up to sign. One may read the raw saturation indices of the two computed eigengenerators in the verifier output. They depend on the starting basis. For the four mandatory rows the primal/dual indices are $4/8,4/16,4/52,29/121000$, respectively. After saturation the geometric index is exactly $m_f^2$. [Česnavičius, Theorem 1.2](https://arxiv.org/abs/1703.02951)

## 4. Exact Shimura stripping and the level-42 control

For an admissible $N=DM$ take $D$ squarefree with an even number of prime factors and $(D,M)=1$. Write $q_{D,M}:J_0^D(M)\to A_{D,M}$ for the **optimal quotient** associated to $f$. Define $q_{D,M}q_{D,M}^\vee=[\delta_{D,M}]$. Write $i_s(D,M)$ and $j_s(D,M)$ for the orders of the image and cokernel of $\Phi_s(J_0^D(M))\to\Phi_s(A_{D,M})$ on geometric components. For distinct $p,r\mid D$, put $D=dpr$. The exact two-prime identity is
$$
\frac{\delta_{d,prM}}{\delta_{dpr,M}}
=\frac{c_p^{\rm geom}(A_{d,prM})\,c_r^{\rm geom}(A_{dpr,M})}
       {i_p(d,prM)^2 j_r(dpr,M)^2}
=\frac{c_r^{\rm geom}(A_{d,prM})\,c_p^{\rm geom}(A_{dpr,M})}
       {i_r(d,prM)^2 j_p(dpr,M)^2}.
$$
This is Ribet–Takahashi's two-prime theorem in Pasten's notation, Proposition 6.13. It applies at $p=2$. Multiplying over ordered pairs of removed primes telescopes the $\delta$'s and gives the exact formula for any admissible $D$. Relative to a fixed Frey model $E$, each step multiplies $c_p^{\rm geom}(E)c_r^{\rm geom}(E)$ by the two optimal-model contact ratios and divides by the two squared map orders displayed above. The condition “$M$ is not prime” in the semistable uniform error estimate is a further hypothesis of that estimate. The two-prime identity only requires the stated admissibility and multiplicative reduction at the two removed primes. [Ribet–Takahashi, Theorem 2](https://doi.org/10.1073/pnas.94.21.11110) · [Pasten, Proposition 6.13 and equation (14), pp. 30, 33](https://arxiv.org/pdf/1705.09251#page=30)

At $N=42,\ D=6,\ M=7$, the Shimura curve has genus one. González–Rotger give the smooth quartic $y^2=-3x^4-34x^2-2187$ and identify its Jacobian as **42a3**, $[1,1,1,-104,101]$. The checker also matches the invariants of the biquadratic Jacobian $y^2=x(x^2-2b x+b^2-4ac)$ to this model with scale 4. The newform is the sole level-42 newform. The optimal map of this one-dimensional Jacobian onto its elliptic quotient is an isomorphism. Thus $\delta_{6,7}=1$ and $j_2(6,7)=j_3(6,7)=1$. Here $\delta$ is the polarization integer of the Jacobian quotient. The displayed quartic has no real point, so it has no degree-one map over $\mathbb Q$ onto its elliptic Jacobian. [González–Rotger, Table 1 and p. 9](https://arxiv.org/pdf/math/0612732#page=8)

The geometric contact vectors at $2,3,7$ are $(4,4,2)$ on the Frey model, $(8,2,1)$ on classical optimal 42a1, and $(2,8,4)$ on quaternionic optimal 42a3. Both optimal degrees and all three contact vectors have already been determined independently of the ratio. Substitution into the two orders of the theorem determines the positive image sizes $i_2(1,42)=4,\ i_3(1,42)=1$. Numerically,
$$
     4=\frac{8\cdot8}{4^2\cdot1^2}
       =\frac{2\cdot2}{1^2\cdot1^2},
\qquad
     \frac{\delta_{1,42}}{\delta_{6,7}}=\frac14(4\cdot4).
$$
Thus both dyadic bits are stripped. The Frey contact product overcounts the ratio by four. The component-image sizes here are inferred using the theorem. The independent inputs are the two degrees and the three elliptic models.

## 5. Structural separation at one fixed Frey branch

**Theorem.** There are two principally polarized, rationally Hecke-isomorphic integral realizations over $\mathbb Q$ with the same level-42 newform, the same optimal elliptic target $E=42{\rm a}1$, and the same Frey model $42{\rm a}2$, whose projector denominators are 4 and 1. They agree as integral Hecke lattices at every odd prime under a rational polarized identification. Thus even specifying the whole selected elliptic curve at every place, all its good Hecke eigenvalues, the local component numbers on both selected elliptic models, and the rational old/new decomposition leaves a dyadic integral invariant undetermined.

*Construction.* Start with $J=J_0(42)$, $q:J\to E$, $C=\ker q$, $F=q^\vee H_1(E,\mathbb Z)$, and $L=H_1(C,\mathbb Z)=\ker Q$. The sum map $E\times C\to J$ has kernel the graph of $E[4]$ since $q q^\vee=[4]$. The polarization on $F$ is four times the elliptic one. Its orthogonal complement $L$ has discriminant group $L^\#/L\simeq(\mathbb Z/4)^2$. Indeed in a unimodular lattice the orthogonal projection onto a primitive sublattice has image its dual, by extension of integral functionals. Projecting the same ambient lattice onto either summand identifies the two discriminant groups with $H/(F+L)$. The hash-checked control gives that quotient explicitly.

In $H\otimes\mathbb Q=F_\mathbb Q\oplus L_\mathbb Q$, put
$$
                    H'=\tfrac12 F\ \oplus\ (L+2L^\#).
$$
The half-scaled $F$ is unimodular. In $L^\#/L$ the subgroup of doubles has order four and is isotropic for the discriminant pairing, since multiplying both entries by 2 kills any value of denominator four. It is maximal isotropic, so $L+2L^\#$ is also unimodular. All maps are Hecke-stable, including the dual lattices by Rosati stability. Moreover $2H\subset H'$ and $2H'\subset H$, proving the assertions at odd primes. On $H$ the selected projector has denominator 4. On $H'$ it is the integral first-factor projection. The elliptic quotient on the second model is induced by $q/2$, with adjoint $q^\vee/2$.

This lattice is realized over $\mathbb Q$. The kernel of the polarization restricted to $C$ is $C\cap q^\vee E\simeq E[4]$. Its subgroup of doubles is defined over $\mathbb Q$. Quotienting $C$ by that maximal isotropic subgroup descends the polarization to a principal polarization on $C'$. The second model is $E\times C'$ with product polarization. The factor identification $H_1(E)\to F_\mathbb Q$ is $q^\vee/2$, and the lattice on $C'$ is $L+2L^\#$. This is a comparison of two actual integral models of the fixed rational carrier. The classical degree on $X_0(42)$ stays four. Within the prescribed power-of-two family, specifying the entire contact at 2 already specifies $k$ through $c_2(E_A)=4k-8$. The obstruction concerns recovering the polarized integral carrier from the constituent data.

The missing invariant is the discriminant gluing of $F$ to $L$, equivalently the image-index lattice $QF\subset QH$, or the induced polarization on the primitive branch. It has group $(\mathbb Z/4)^2$ in $H$ and is trivial in $H'$. Section 4 gives a second, classical/quaternionic comparison on actual Shimura Jacobians in which the optimal target also changes.

A separate component-map control fixes even the ambient abelian variety. On the principally polarized product $E^4$ compare $q_0(x)=x_1$ and $q_1(x)=x_1+x_2+x_3+x_4$. Both have the same integral section in the first coordinate and connected kernel. At every prime the two maps on component groups are isomorphic under an integral change of coordinates on the source. Their image is the full $\Phi_p(E)$, their cokernel is trivial, and their kernel is $\Phi_p(E)^3$. Their polarization integers are nevertheless 1 and 4, the squared lengths of the primitive rows $(1,0,0,0)$ and $(1,1,1,1)$. This product example tests component-map indices even when these are supplied. It has multiplicity four under scalar Hecke action. The preceding pair retains rational multiplicity one at the selected branch of level 42.

## 6. Reproduction and Carbon handoff

From the repository root run

~~~sh
uv run --python 3.12 --script attacks/checks/brief1_frey_dyadic_astra_check.py
~~~

To emit the matrices as JSON, append `--dump-bases /path/to/output`. To select just the four original levels, append `--A 8 16 32 64`. The verifier uses the adjacent Wave 1 checker for its Manin presentation (SHA-256 `77ed8e0e15705d0aaf24c0dc717d1aece63e998b9d30be521ea6d3f6ebd0ddee`). FLINT supplies integer and finite-field linear algebra, PARI supplies exact weight-two Fourier bases, and the high-level binary row reduction uses integer NumPy arrays.

The gzip appendix is one JSON object keyed by the five conductor strings. Its SHA-256 is `4fd8e6f441d05092e2eff7b663b470b5f399c680c76db91c204178264e95f391`. Each entry records the separate digest of its two primal columns and two dual rows. The five-level verifier with basis export exited 0. Reloading the appendix reproduced all five exports, the matrices $QB$, the four full integral images $QK$, and both unimodular old charts at those four levels.

**Integral bases.** Order the Manin symbols by the sorted normalized $(c:d)$. The basis element indexed by $g$ in `cycles` is its lifted relative generator minus the listed integral tree combination. The dual basis reads its non-tree coordinates. `B_columns` and `Q_rows` in the appendix are in that exact order. The dual rows are in row Hermite form and $QB=mI_2$. At the four mandatory levels the appendix also specifies integral bases for all of primal and dual old and new homology. To decode an old chart, let $K_0$ be its thin-column matrix and permute its rows by the recorded permutation. Write $K_0=\binom{M}{D_0}$, where the prefix has the recorded size $u$ and $K_0$ has $s$ columns. Its recorded unimodular $T$ satisfies $TM=\binom{I_s}{0}$. An integral row basis of the annihilator in permuted coordinates consists of the rows $(T_{s+1:u},0)$ and $(-D_0T_{1:s},I_{n-u})$. Undo the permutation. Together with $(T_{1:s},0)$ these rows are a unimodular basis, proving primitivity. The thin columns in the dual-old chart are the primal new basis and conversely in the primal-old chart. [Basis appendix](brief1_frey_dyadic_astra_bases.json.gz) · [Runnable verifier](../checks/brief1_frey_dyadic_astra_check.py)

**Why the index calculation is integral.** For each $p\mid N$, the two degeneracy maps on paths are $z\mapsto z,pz$ to level $N/p$. Stack their pushforwards as $D$. The annihilator of the degeneracy pullbacks gives $K=\ker_\mathbb Z D$, a primitive lattice. For the opposite variance, the first transfer sums the $p+1$ lifts of a lower Manin symbol and the second is $W_p$ applied to the first. This follows since $z\mapsto W_p z$ followed by forgetting level agrees with $z\mapsto pz$ up to $\Gamma_0(N/p)$. Their columns give the rational old span and the dual new annihilator. The expected new rank is $2\sum_{d\mid N}(-2)^{\omega(d)}g(X_0(N/d))$, by inversion of the squarefree oldform multiplicities.

On the first four levels an independent minor modulo 65521 and an exact rational solve give integer columns $Z$ spanning the rational kernel. If $H_R$ is a row basis for their row lattice, **$ZH_R^{-1}$** is a full integral kernel basis because a rational column $Zx$ is integral exactly when $H_Rx$ is integral. The checker verifies every original equation on that basis. The eigenbasis calculation uses Atkin–Lehner projectors, exact Hecke null vectors, a modular rank certificate and rank-two saturation on **both** sides. Their signed rational homology dimensions before applying good Hecke operators are $2,14,44,36$.

At 32766 the pencil $(T_5-a_5)+11(T_7-a_7)+43(T_{11}-a_{11})$ has rank 11248 modulo 65521 on both sides. Here $(a_5,a_7,a_{11})=(-2,0,-4)$. Short modular lifts are only candidates until every equation is checked over the integers. The two exact solutions on each side certify the rational nullity and saturation gives $QB=mI_2$. For the intermediate dyadic image the 13776 degeneracy rows initially have rank 9479 modulo 2. Integer row combinations divisible by two, followed by exact division to tracked binary precision, supply nine more independent rows in the same rational span. The rational rank is 9488. The final mod-2 rank equals it, so these rows span the saturated $\mathbb Z_2$-row lattice. The computation retains at least 40 bits. Reducing $Q$ against those rows through 13 bits gives the two rows on the free coordinates of the kernel. Appending $8192I_2$ is exact since $QF=mI_2$ and $m/8192$ is a 2-adic unit. This certifies both starred groups.

**Matrices for the relay.** In the fixed primitive coordinates the following $U,V$ satisfy $U\mathbb Z^2=QK$, $UV=mI_2$. At 32766 these equalities are over $\mathbb Z_2$, with the last identity written using $2^{13}I_2$. Each four-tuple lists a matrix in row-major order.

| $N$ | $U$ | $V$ | $\operatorname{SNF}(U)$ | $\operatorname{SNF}(V)$ |
|---:|---|---|---|---|
| 42 | (4,0,0,4) | (1,0,0,1) | (4,4) | (1,1) |
| 510 | (64,32,0,32) | (2,−2,0,4) | (32,64) | (2,4) |
| 2046 | (96,0,0,384) | (16,0,0,4) | (96,384) | (4,16) |
| 2730 | (2048,1024,0,512) | (4,−8,0,16) | (512,2048) | (4,16) |
| 32766 | (128,32,0,32) | (64,−64,0,256) | (32,128)* | (64,256)* |

At 42 the two columns of $B$, transposed for display, and the two rows of $Q$ are
$$
 B^t=\begin{pmatrix}2&-1&-1&-1&2&0&-1&-2&2&1\\2&0&-1&-1&1&0&0&-2&1&2\end{pmatrix},\qquad
 Q=\begin{pmatrix}1&0&0&-1&0&1&-1&0&1&-2\\0&1&0&0&0&1&1&0&0&2\end{pmatrix}.
$$
For the separation example take the column Hermite basis of $[B,\ 2\ker_\mathbb Z Q,\ 4I_{10}-BQ]$ and divide it by two. These are actual basis columns of $H'$ because $L^\#=(1-e_f)H$. The verifier checks covolume one and conjugates the projector into this basis over the integers.

**Exact open sub-bound.** Set $o_k=v_2(m_f/r_n)$ and $s_k=v_2(r_w)$. Uniformly for $A=2^k,\ k\ge3$,
$$
 (o_k+s_k)\log2\ \le\ v_2(m_f)\log2\
 \le (o_k+s_k)\log2+\omega(N)\log2 .
$$
Thus it suffices to bound $(o_k+s_k)\log2\le C_1\log N+C_0$ on a specified infinite subfamily. The two terms price oldforms and congruences inside the identical Atkin–Lehner chamber. The signs already cost at most $\log N$. The level-42 pair shows precisely what a proof using local curve data must recover about the classical integral lattice. The smallest outstanding finite test in this relay is the five-bit Fourier allocation at $A=128$.
