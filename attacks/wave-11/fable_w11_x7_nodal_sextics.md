# Integral curves of degree at most six on the Fermat septic: no rational sextic, exactly 1,029 space sextics

**Theorem (computer-assisted).** Let $X_7\subset\mathbb P^3$ be the surface $x_0^7+x_1^7+x_2^7+x_3^7=0$ over $\overline{\mathbb Q}$. Every integral curve of degree $d\le 6$ on $X_7$ appears in this table.

| $d$ | Curves | Number | Geometric genus |
|---|---|---:|---|
| 1 | the lines $x_p=-\zeta^a x_q,\ x_r=-\zeta^b x_s$ | 147 | 0 |
| 4 | the plane quartic left by three coplanar lines | 343 | 3, smooth |
| 6 | the plane sextic left by a line $L$ in a plane through $L$ | one pencil per line | 6, 8 or 10 (cited, §6) |
| 6 | the space sextics $g\cdot C_s$ of §4 | 1,029 | 4, smooth |

There is no integral curve of degree 2, 3 or 5. Consequently:

- no integral nonplanar sextic on $X_7$ has geometric genus 0, 1, 2 or 3, so **no rational sextic exists**;
- an integral nonplanar sextic has arithmetic genus 4 and is smooth; the values $p_a=1,2,3$ do not occur at all, with any singularities and any stabilizer;
- the only integral curves of degree at most six and geometric genus at most two are the 147 lines, so every morphism $\mathbb P^1\to X_7$ given by forms of degree at most six maps onto a line;
- the nonplanar sextic statement also holds over $\overline{\mathbb F}_p$ for $p=29,71,113$.

The proof is a lattice classification. It does not use the descent to $\mathbb Q(\zeta_7)$ or any reduction of a hypothetical curve. Characteristic zero is treated directly.

| Question of the brief | Verdict | Basis |
|---|---|---|
| Weapon 1, descent of a nonplanar rational sextic to $\mathbb Q(\zeta_7)$ | **PROVED** (claim confirmed, now vacuous) | §8. Its two inputs, rank 91 of the line lattice and Picard number 91, are re-derived here. |
| Weapon 1, nonplanar rational sextics over $\overline{\mathbb F}_{29}$, $\overline{\mathbb F}_{71}$, $\overline{\mathbb F}_{113}$ | **PROVED** none exist; inputs **COMPUTED** | §7. Stated over the algebraic closure, so it covers every finite extension of the prime field. |
| Weapon 2, $p_a=4$ | **PROVED**: exactly the 1,029 curves $g\cdot C_s$, smooth of genus 4, none rational | §3, §4, §6 |
| Weapon 2, $p_a=3$ and $p_a=2$; also $p_a=1$ | **PROVED** empty. Existence of such a curve is **REFUTED**. | §3, §6. Every incidence vector passing the five necessary conditions belongs to a plane sextic or to a curve $g\cdot C_s$. |
| Weapon 3, the W10-04 third-order identity and the degree-57 Plücker system | **QUALIFIED** | §9. Closed as a consequence: their only solutions in sextic forms are covers of lines. The systems themselves were not analysed. |
| Lean formalization | **OPEN** | Nothing here is formalized. |

Pinned base: `5622106ffc8353fa3b913cbc638afef71ab566a8`. During the work the branch head advanced to `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`, which added the concurrent report compared in §10. All computations are exact and are reproduced by one standalone verifier in about six seconds (§12).

## 1. The lines and their lattice

Write $\zeta=e^{2\pi i/7}$. For each of the three pairings $\{p,q\}\sqcup\{r,s\}$ of the coordinates, namely $\{0,1\}\sqcup\{2,3\}$, $\{0,2\}\sqcup\{1,3\}$, $\{0,3\}\sqcup\{1,2\}$, and each $a,b\in\mathbb Z/7$, the line $L_{i,a,b}:x_p=-\zeta^ax_q,\ x_r=-\zeta^bx_s$ lies on $X=X_7$. Let $\pi_i$ be the set of 49 lines of pairing $i$, let $H$ be the plane class and $G$ the $147\times147$ intersection matrix. Adjunction with $K_X=3H$ gives $L^2=-5$, and for an integral curve $C$ of degree $d$
$$C^2=2p_a(C)-2-3d .$$
Let $S=\mathbb Z^{147}/\ker G$ be the lattice spanned by the lines.

**[COMPUTED]** Stage `lattice` establishes the following with exact arithmetic. [Lattice stage](../checks/fable_w11_x7_nodal_sextics_check.py#L335-L407)

- The incidence formula used for $G$ agrees with exact incidence of Plücker coordinates in $\mathbb Z[\zeta_7]$ for all 10,731 pairs. Each line meets 26 others.
- $G^4=343\,G^2+2058\,G$, so the minimal polynomial is $x(x-21)(x+7)(x+14)$. The traces of $G,G^2,G^3$ give the spectrum $21^{1},(-7)^{72},(-14)^{18},0^{56}$. Hence $\operatorname{rank}S=91$.
- The pseudo-inverse of $G$ has denominator $12348=2^2\cdot3^2\cdot7^3$, the ranks of $G$ modulo 2 and 3 are 91, and the local Smith form at 7 is $1^{48},7^{38},49^{5}$. Hence $S^*/S\simeq(\mathbb Z/7)^{38}\oplus(\mathbb Z/49)^{5}$, of order $7^{48}$.
- The seven lines in each of the 42 planes $x_p=-\zeta^ax_q$ or $x_r=-\zeta^bx_s$ have sum $H$. The fourteen lines in each of the 21 quadrics $x_0x_3=\lambda x_1x_2$, $x_0x_2=\lambda x_1x_3$, $x_0x_1=\lambda x_2x_3$ with $\lambda^7=1$ have sum $2H$. These relations span $\ker G$, of rank 56.

The plane statement is immediate: such a plane cuts $X$ in $x_r^7+x_s^7=0$. For the quadric $x_0x_3=\lambda x_1x_2$ put $u_i=x_i^7$. On $X$ one has $u_0u_3=u_1u_2$ and $\sum u_i=0$, so $(u_0+u_1)(u_0+u_2)=u_0\sum u_i=0$. The section therefore lies on 14 lines, 7 from each of two pairings, and has degree 14.

## 2. Five necessary conditions

Let $k$ be algebraically closed of characteristic 0 or $p\in\{29,71,113\}$, and assume the numerical group of $X_k$ is $S$ (§5, §7). Let $C$ be an integral curve of degree $d\le6$ on $X_k$ other than the 147 lines, with incidence vector $m=(C\cdot L)_L$. For a pairing $i$ put $T_i=\sum_{L\in\pi_i}\binom{m_L}{2}$.

**Proposition.** **[PROVED]**

- **N1.** $m\ge0$.
- **N2.** The entries of $m$ on the seven lines of each of the 42 special planes sum to $d$.
- **N3.** The entries on the fourteen lines of each of the 21 special quadrics sum to $2d$.
- **N4.** $m\in G\,\mathbb Z^{147}$. In particular $m\bmod7$ lies in the column space of $G$ modulo 7, a code of dimension 48.
- **N5.** $T_i\le(d-1)^2-p_a(C)\le(d-1)^2$ for $i=0,1,2$.

N1 to N4 follow from §1 and $[C]\in S$. N5 rests on three lemmas.

**Lemma 1 (vertex avoidance).** $C$ contains no point at which two coordinates vanish.

*Proof.* Suppose $x_p=x_q=0$ at a point of $C$, and let $t$ be a point of the normalization above it. Then $x_p^7+x_q^7$ vanishes at $t$ to order at least 7, hence so does $x_r^7+x_s^7=\prod_b(x_r+\zeta^bx_s)$. Exactly one factor vanishes at the point. It is a section of a line bundle of degree $d\le6$ vanishing to order at least 7, so it vanishes identically on $C$. Then $C$ lies in a special plane, whose section consists of seven of the 147 lines. $\square$

**Lemma 2.** Let $H_i$ be the group of order seven generated by $\operatorname{diag}(\zeta,\zeta,1,1)$, $\operatorname{diag}(\zeta,1,\zeta,1)$, $\operatorname{diag}(\zeta,1,1,\zeta)$ for $i=0,1,2$. It maps every line of $\pi_i$ to itself, and $gC\ne C$ for $g\in H_i\setminus\{1\}$.

*Proof.* The fixed points of $g$ in $\mathbb P^3$ are the two edges $x_p=x_q=0$ and $x_r=x_s=0$. Choose a plane $\alpha x_p+\beta x_q=0$ not containing $C$. It is $H_i$-invariant. If $gC=C$, the divisor it cuts on $C$ is invariant, has degree $d$, and its support avoids the fixed points by Lemma 1. Each orbit has seven points of equal multiplicity, so $7\mid d$, which is false. $\square$

**Lemma 3 (translate identity).** For every $c\in S\otimes\mathbb Q$ and $i=0,1,2$,
$$\sum_{g\in H_i}g_*c=2(c\cdot H)\,H-\sum_{L\in\pi_i}(c\cdot L)\,L .$$

*Proof.* Both sides are linear in $c$, the lines span, and the form is nondegenerate. It suffices to pair both sides with every line for $c$ a line. These $3\cdot147\cdot147=64{,}827$ integer identities are checked exactly. [Translate identity](../checks/fable_w11_x7_nodal_sextics_check.py#L381-L399) $\square$

*Proof of N5.* Pair Lemma 3 for $c=[C]$ with $C$. The 49 lines of $\pi_i$ fill seven special planes, so $\sum_{\pi_i}m_L=7d$ and $\sum_{\pi_i}m_L^2=2T_i+7d$. With $C^2=2p_a-2-3d$,
$$\sum_{g\in H_i\setminus\{1\}}C\cdot gC=2d^2-(2T_i+7d)-(2p_a-2-3d)=2(d-1)^2-2p_a-2T_i .$$
By Lemma 2 the left side is a sum of intersection numbers of distinct integral curves. $\square$

The planar curves attain the bound. A plane sextic $H-L$ has $T_i=15=25-10$ in the pairing of $L$, and a plane quartic has $T_i=6=9-3$. The curves $C_s$ of §4 have $T_i=17\le21$ and $\sum_{g\ne1}C\cdot gC=8$.

## 3. The enumeration

**Single pairing.** For one pairing the entries of $m$ form a $7\times7$ matrix $M$ indexed by $(a,b)$. By N1, N2, N4 and N5 it has non-negative entries, all row and column sums equal to $d$, cost $\sum\binom{M_{ab}}2\le(d-1)^2$, and its reduction modulo 7 lies in the projection of the line code to that pairing. The three projections are the same code of dimension 21.

The rows are the compositions of $d$ into seven parts, 924 for $d=6$. The 28 parity checks are put in echelon form by last row; $0,1,2,6,6,6,7$ of them end in rows $0,\dots,6$. A depth-first search over rows keeps the syndromes of the pending checks and finds each next row by table lookup. The constraint set is invariant under the 294 maps $(a,b)\mapsto(ua+v,ub+w)$, $u\in(\mathbb Z/7)^\times$. Every solution is therefore a translate of one whose first row has the least cost among its rows, hence cost at most $\lfloor(d-1)^2/7\rfloor$, and is lexicographically least under $b\mapsto ub+w$. For $d=6$ there are 16 such first rows.

**[COMPUTED]** For $d=6$ the search visits $11{,}628+83{,}998+42{,}374+1{,}588+511+434$ nodes, finds 434 canonical solutions and expands them to **28,483 matrices**. The set is closed under transposition and under $b\mapsto-b$, two symmetries of the code that the reduction did not use. [Search](../checks/fable_w11_x7_nodal_sextics_check.py#L457-L575) · [Stage](../checks/fable_w11_x7_nodal_sextics_check.py#L594-L611)

**Join.** A triple $(M_0,M_1,M_2)$ must satisfy N3 and the 15 joint parity checks of the line code. The verifier does this twice. The first route keys every matrix by its exact diagonal and antidiagonal sums, which are the quadric sums, together with the joint residues. The second route enumerates every triple in the line code modulo 7 and then tests the 21 quadric sums from the line sets of §1.

**[COMPUTED]** The first route keeps 9,863 matrices and 159,544 compatible pairs. The second meets 572,173 pairs and 107,016 code triples. Both return the same **1,176 vectors**:

- 147 vectors $m=(1-G_{L,L'})_{L'}$, the classes $H-L$, with an entry 6;
- **1,029 vectors** with 72 entries 0, 24 entries 1 and 51 entries 2, hence $T_0=T_1=T_2=17$.

[Join stage](../checks/fable_w11_x7_nodal_sextics_check.py#L733-L817)

**Degrees one to five.** **[COMPUTED]** The same code with $d=1,\dots,5$ gives the following. For $d=1$ it applies to a hypothetical line outside the 147.

| $d$ | Single-pairing matrices | Triples in the code modulo 7 | Vectors passing N1 to N5 |
|---:|---:|---:|---:|
| 1 | 14 | 0 | 0 |
| 2 | 91 | 0 | 0 |
| 3 | 364 | 0 | 0 |
| 4 | 1,260 | 343 | 343 |
| 5 | 6,902 | 0 | 0 |

The 343 vectors in degree four are those of $H-L_1-L_2-L_3$ over the 343 triangles of coplanar lines. This reproduces the earlier closure of degrees up to five by an independent method and serves as a known-answer control of the code. [Control stage](../checks/fable_w11_x7_nodal_sextics_check.py#L834-L869) · [Earlier closure through degree five](../wave-10/astra_w10_x7_nodal_and_quintics.md#L54-L102)

An earlier depth-first search written in C over the same single-pairing constraints, without the symmetry reduction, visited $1.41\times10^{9}$ nodes and returned the identical set of 28,483 matrices. It is not among the deliverables.

## 4. The space sextics

Let $e_1,\dots,e_4$ be the elementary symmetric functions of $x_0,\dots,x_3$. For a root $s$ of $7s^3-7s^2+1$ put
$$C_s:\quad e_2=s\,e_1^2,\qquad e_3=(2s-1)\,e_1^3 .$$

**[PROVED, with computed certificates]** [Curves stage](../checks/fable_w11_x7_nodal_sextics_check.py#L989-L1048)

1. *$C_s\subset X_7$.* Newton's identity expresses $\sum x_i^7$ as
   $e_1^7-7e_1^5e_2+7e_1^4e_3+14e_1^3e_2^2-7e_1^3e_4-21e_1^2e_2e_3-7e_1e_2^3+14e_1e_2e_4+7e_1e_3^2+7e_2^2e_3-7e_3e_4$.
   The terms containing $e_4$ are $-7e_4(e_1^3-2e_1e_2+e_3)$ and cancel on $C_s$. The rest becomes $(7s^3-7s^2+1)\,e_1^7$, identically in $s$.
2. *Field of definition.* The cubic has discriminant 49 and $1/s=\zeta+\zeta^{-1}-\zeta^2-\zeta^{-2}$ up to conjugation. So $C_s$ is defined over the real cubic subfield of $\mathbb Q(\zeta_7)$ and the three curves are conjugate.
3. *Smoothness.* In the chart $x_3=1$ the ideal of the two equations, the $2\times2$ minors of their Jacobian and the cubic has Gröbner basis $\{1\}$ over $\mathbb Q$. The curve is invariant under all coordinate permutations, so the chart suffices. A smooth complete intersection is connected. Hence $C_s$ is a smooth integral canonical curve of degree six, genus four and $C_s^2=-12$. Its quadric $e_2=se_1^2$ is smooth, since its matrix has eigenvalues $-\tfrac12$ and $\tfrac{3-8s}{2}$, so $C_s$ has type $(3,3)$.
4. *Incidence.* For a line $L$ the number $C_s\cdot L$ is the degree of the greatest common divisor of the two equations restricted to $L$. The verifier computes all 147 numbers at a prime above 29, where $X_7$, the lines and $C_s$ have good reduction (§7); intersection numbers are constant in such a family. The $3\cdot343$ translates $g\cdot C_s$ by the diagonal group $\mu_7^4/\mu_7$ have 1,029 distinct incidence vectors, and **these are exactly the 1,029 nonplanar vectors of §3**. The exact pseudo-inverse confirms $c^2=-12$ from the vectors alone.

A singular point of a reduction of $C_s$ has at most two distinct coordinate values, since the gradients of $e_1,e_2,e_3$ are independent at a point with three distinct coordinates. The three cases give the resultants $320$, $13$ and $10{,}228{,}672=2^6\cdot181\cdot883$. So the reduction is smooth at every prime outside $\{2,3,5,7,13,181,883\}$.

Supplementary facts, computed in scratch and not asserted by the verifier: the monomial group of order 8,232 has three orbits of 343 curves with stabilizer $S_4$; $C_s\cdot C_{s'}=12$ for two roots, concentrated at the six points $e_1=e_2=e_3=0$; and $C\cdot gC\in\{0,2,3,4,5,6,8,10,12\}$ for the 342 nontrivial diagonal $g$.

## 5. The Néron–Severi group is the line lattice

Two facts are needed: $\rho(X_{7,\overline{\mathbb Q}})=91$ and $\operatorname{Num}(X_{7,\overline{\mathbb Q}})=S$. Both are in the literature (§11). Both are also certified here.

**Picard number.** **[COMPUTED]** For $p\equiv1\pmod7$ the eigenvalues of Frobenius on the primitive second cohomology are the 186 Jacobi sums $J(\alpha)$ attached to the characters $\alpha\in(\mathbb Z/7\setminus0)^4$ with $\sum\alpha_i=0$ (Weil). At $p=29,71,113$ exactly 90 of them equal $p$ times a root of unity, tested exactly in $\mathbb Z[\zeta_7]$. Injectivity of the cycle class map gives $\rho(X_{7,\overline{\mathbb F}_p})\le91$. Specialization and $\operatorname{rank}S=91$ give $91\le\rho(X_{7,\overline{\mathbb Q}})\le\rho(X_{7,\overline{\mathbb F}_p})\le91$. The same sums reproduce the point counts 3,129, 9,303 and 23,709. [Jacobi sums](../checks/fable_w11_x7_nodal_sextics_check.py#L1155-L1221)

**Saturation.** Since $\operatorname{Num}/S\subseteq S^*/S$ is a 7-group, only saturation at 7 is in question.

**[PROVED, with a computed certificate]** At $p=13\equiv-1\pmod7$ the map $\psi:y\mapsto(y_i^2)$ sends the Hermitian surface $\sum y_i^{14}=0$ onto $X_7$ with degree 8. Every isotropic line $\ell$ over $\mathbb F_{169}$ lies on the Hermitian surface. By the projection formula $\psi_*\ell\cdot L=\ell\cdot\psi^*L$, and $\psi^*L$ is the sum of four lines. This gives an integer column $A_\ell$ for each $\ell$. For 80 such lines, with fixed seed, the rank modulo 7 of $G$ is 48 and that of $[\,G\mid A\,]$ is 91. [Certificate](../checks/fable_w11_x7_nodal_sextics_check.py#L1053-L1150)

Let $c\in\operatorname{Num}(X_{7,\overline{\mathbb Q}})$ with $7c=\sum c_LL$. Pairing with a line or with $\psi_*\ell$ in characteristic 13 gives an integer, so $(c_L)\bmod7$ lies in the left kernel of $[\,G\mid A\,]$ modulo 7. That kernel has dimension $147-91=56$ and contains the reduction of $\ker_{\mathbb Z}G$, which also has dimension 56 and annihilates $A$ because its elements are numerically trivial. So $(c_L)\equiv k\pmod7$ with $k\in\ker_{\mathbb Z}G$, and $c=\sum\frac{c_L-k_L}{7}L\in S$. Hence $\operatorname{Num}(X_{7,\overline{\mathbb Q}})=S$.

## 6. Proof of the theorem

Let $C$ be an integral curve of degree $d\le6$ other than the 147 lines. By §2 its vector satisfies N1 to N5, so by §3 either $d=4$ and $m$ is one of 343 vectors, or $d=6$ and $m$ is one of 1,176 vectors. The lines span $\operatorname{Num}\otimes\mathbb Q$, so $m$ determines the numerical class of $C$.

- *$d=4$.* $C\equiv R$ with $R$ the quartic left in a plane $x_0+\zeta^ax_1+\zeta^bx_2+\zeta^cx_3=0$. All 343 planes are diagonal translates of $\sum x_i=0$, where $(x+y+z)^7-x^7-y^7-z^7=7(x+y)(y+z)(z+x)\,[(e_1^2-e_2)^2+e_1e_3]$ and the quartic factor is smooth. As $C\cdot R=R^2=-8<0$, $C=R$.
- *$d=6$, vector of $H-L$.* Then $C\cdot L=6$. A plane through $L$ and a further point of $C$ meets $C$ in degree at least 7 unless it contains $C$. So $C$ is the plane sextic left by $L$.
- *$d=6$, one of the 1,029 vectors.* Then $C\equiv g\cdot C_s$ and $C\cdot gC_s=-12<0$, so $C=g\cdot C_s$.

A hypothetical line outside the 147 is excluded by the row $d=1$. $\square$

The genera 6, 8 and 10 of the integral plane sextics are quoted from the earlier plane-pencil classification and were not re-derived. [Plane pencil](../wave-08/webui_audit_w8_part1_carbon.md#L137-L146)

## 7. Characteristic 29, 71 and 113

**Theorem.** **[PROVED, inputs COMPUTED]** Let $p\in\{29,71,113\}$. An integral sextic on $X_{7,\overline{\mathbb F}_p}$ is either the plane sextic left by one of the 147 lines, or one of 1,029 smooth curves of genus four, the reductions of the $g\cdot C_s$. All of the latter are defined over $\mathbb F_p$. No integral nonplanar sextic over $\overline{\mathbb F}_p$ has geometric genus below four. Likewise $X_{7,\overline{\mathbb F}_p}$ carries exactly 147 lines, no integral curve of degree 2, 3 or 5, and in degree four only the integral ones among the 343 residual plane quartics.

*Proof.* $X_7$ and the 147 lines have good reduction and the same matrix $G$. By §5, $\rho(X_{7,\overline{\mathbb F}_p})=91$, so $S$ has finite index in $N_p=\operatorname{Num}(X_{7,\overline{\mathbb F}_p})$, and $N_p/S\subseteq S^*/S$ is a 7-group. The specialization map of Néron–Severi groups is injective with torsion-free cokernel after inverting $p$ (Maulik–Poonen, Proposition 3.6). With equal ranks the cokernel is a $p$-group, hence so is $N_p/S$. Therefore $N_p=S$. Adjunction, Lemmas 1 to 3 and the enumeration are independent of the characteristic, so §2 and §3 apply. For each of the three roots of the cubic modulo $p$ the Gröbner basis of the singular locus modulo $p$ is $\{1\}$, and the 1,029 incidence vectors computed modulo $p$ equal those of §3. The argument of §6 concludes. $\square$ [Finite stage](../checks/fable_w11_x7_nodal_sextics_check.py#L1271-L1347)

| $p$ | Roots of $7s^3-7s^2+1$ | Jacobi sums equal to $p\cdot$root of unity | Points of $X_7(\mathbb F_p)$ | Points off the 147 lines |
|---:|---|---:|---:|---:|
| 29 | 2, 7, 21 | 90 of 186 | 3,129 | 0 |
| 71 | 7, 28, 37 | 90 of 186 | 9,303 | 0 |
| 113 | 37, 92, 98 | 90 of 186 | 23,709 | 8,232 |

At 29 each $C_s$ has 54 points over the prime field, all on the Fermat lines as the table demands, and within the Weil bound $30\pm8\sqrt{29}$ for genus four.

## 8. Audit of the descent claim

*Claim of the Wave 10 report.* An integral nonplanar rational sextic $C\subset X_{7,\overline{\mathbb Q}}$ is defined, as a closed subscheme, over $K=\mathbb Q(\zeta_7)$; at a prime above 29, 71 or 113 its reduction is a geometrically integral rational sextic. [Claim](../wave-10/astra_w10_x7_sextics_c2_c4_nodal.md#L57-L79) · [Earlier audit](../wave-10/carbon_audit_astra_w10_x7_m72.md#L67-L74)

**Verdict on the descent: PROVED.** The argument has four steps and each holds.

1. The 147 lines are defined over $K$. Immediate from their equations.
2. They span $\operatorname{NS}\otimes\mathbb Q$. This needs $\operatorname{rank}G=91$ and $\rho=91$. Both are re-derived here without the literature (§1, §5).
3. Hence $\operatorname{Gal}(\overline{\mathbb Q}/K)$ fixes every numerical class, and $\sigma C\equiv C$.
4. A nonplanar integral sextic has $p_a\le4$ by Castelnuovo, so $C^2=2p_a-20<0$ and $C\cdot\sigma C<0$ forces $\sigma C=C$. Galois descent applies to the closed subscheme.

Two qualifications. The normalization is a conic over $K$ that may have no $K$-point; the earlier reports handle this and it does not affect the image curve. The reduction step, with its Wronskian sub-lemmas in characteristic 29, was not re-derived here. It is no longer needed: §6 excludes the curve in characteristic zero directly, and §7 shows independently that the special fibre has no room for it.

The descent mechanism applies to any integral curve of negative self-intersection. It is consistent with §4: the 1,029 genus-four curves are defined over $K$, and the three $C_s$ over its cubic subfield.

## 9. The arithmetic-genus strata and the W10-04 systems

The Wave 10 register left four rows open for a trivial-stabilizer rational sextic. With $T=T_0+T_1+T_2$ they read $T=72$ for $p_a=1$, $65\le T\le69$ for $p_a=2$, $58\le T\le66$ for $p_a=3$ and $51\le T\le63$ for $p_a=4$. [Register](../wave-10/astra_w10_x7_sextics_c2_c4_nodal.md#L93-L112) · [Wave 11 formulation by arithmetic genus](astra_w11_full_hindsight_rereview.md#L158-L172)

| Row | Outcome | Reason |
|---|---|---|
| $p_a=4$ | **PROVED**: 1,029 curves, none rational | The only admissible value is $T=51$, the lower end of the window. The curves are smooth $(3,3)$ curves on smooth quadrics. A quadric cone does not occur. |
| $p_a=3$ | **PROVED** empty | No vector in the window, on or off a quadric. |
| $p_a=2$ | **PROVED** empty | No vector in the window. |
| $p_a=1$ | **PROVED** empty | No vector with $T=72$. |

The upper ends of these windows are three times the bound N5, so N5 alone cannot close them. What closes them is the lattice: of the 107,016 triples of single-pairing matrices in the line code modulo 7, only 1,176 pass the quadric sums N3, and all of these are classes of actual curves.

**Weapon 3.** The third-order identity and the degree-57 Plücker system of W10-04 are necessary conditions on four sextic forms parametrizing a curve on $X_7$. [Identity](../wave-10/webui_audit_w10_03_04_carbon.md#L92-L99) By the theorem every morphism $\mathbb P^1\to X_7$ of degree at most six has a line as image, in characteristic zero. So these systems have no solution other than covers of lines. **This closes their geometric content; it is not an analysis of the systems.** A direct algebraic or formal refutation remains open and is now only a formalization target.

**Limit of the method.** Lemmas 1 and 2 need $d<7$. In degree seven the coordinate plane sections pass through the excluded points, and a curve may be invariant under $H_i$. Degrees seven and above are untouched by this report.

## 10. Agreement with the concurrent contact-divisor exhaustion

A concurrent Wave 11 report exhausts all 237,554,156 effective divisors of degree six on the plane Fermat septic over $\mathbb F_{29}$ that could be the contact divisor of the plane projection of a sextic defined over $\mathbb F_{29}$. It finds exactly 588 with full seventh-order contact, 147 of them with noncollinear support, in three orbits of 49 under the diagonal scalings, each plane sextic with 54 smooth affine points. It concludes geometric genus at least three over the prime field, and lists the classification at 71 as open. [Tables](astra_w11_x7_pa4_and_p29_sieve.md#L62-L84) · [Published plane sextics](../lean_direct/Wave11_Wall2_X7_QuadricSextics_And_Rigidity.lean#L29-L49)

The classification of §7 predicts these numbers, and the verifier confirms the match. **[COMPUTED]**

- *Noncollinear, 147.* Projection from $(0:0:0:1)$ has deck group inside the diagonal group, so the 1,029 curves have $1{,}029/7=147$ images. The verifier computes the three plane sextics as resultants, checks that their 49 scalings are 147 distinct equations, and finds among them the three published equations with 54 smooth points: rows 1, 2 and 6 of the published list are images of diagonal translates of $C_s$ for $s=7,21,2$. Each plane model has 54 smooth and no singular affine point over $\mathbb F_{29}$, equal to the number of points of $C_s$. [Projection check](../checks/fable_w11_x7_nodal_sextics_check.py#L1223-L1268)
- *Collinear, 441.* A plane sextic left by a line projects to a sextic whose contact divisor lies on a line through one of the 21 cusps of the plane septic. Of the 30 lines over $\mathbb F_{29}$ through a cusp, one is the tangent, one is a coordinate axis and seven pass through two further cusps. The remaining 21 give $21\cdot21=441$. This count is derived by hand and is not in the verifier.

So the two methods agree exactly on the prime field of 29. The exhaustion is a search over divisors; the classification here identifies its 147 survivors as genuine smooth curves of genus four, extends the statement to $\overline{\mathbb F}_{29}$, and settles 71 and 113.

## 11. External inputs, dead ends and what was not done

**External theorems used.** Adjunction and the invariance of intersection numbers under specialization; Galois descent; Weil's description of Frobenius on Fermat hypersurfaces by Jacobi sums; injectivity of the cycle class map; the projection formula; Maulik–Poonen, *Néron–Severi groups under specialization*, Duke Math. J. 161 (2012), Proposition 3.6. Castelnuovo's bound is used only in §8.

**Literature for §5, not relied upon.** Schütt, Shioda and van Luijk, *Lines on Fermat surfaces*, J. Number Theory 130 (2010): the lines generate the Néron–Severi group for all degrees up to 100 coprime to 6. Degtyarev, *Lines generate the Picard groups of certain Fermat surfaces*, J. Number Theory 147 (2015): the same for every degree coprime to 6. Aoki and Shioda for $\rho=91$.

**Dead ends.** Before the lattice route the following gave no contradiction from the absence of off-line points at 29 and 71: Weil and character-sum bounds for the hypothetical curve, Stöhr–Voloch, point counts on the associated double covers, and multiplicity counts at the special plane points. A brute-force search for parametrizations over $\mathbb F_{29}$ or $\mathbb F_{71}$ is out of reach.

**Not done.**

- Weapon 3 was not attacked directly (§9).
- Nothing is formalized in Lean. The enumeration is certified by exact recomputation, two implementations and the known-answer rows, not by a proof assistant.
- The genera of the plane sextics are quoted. In characteristic $p$ they are not determined here; only that every integral plane sextic is left by a line.
- The reduction step of the Wave 10 descent claim was not re-audited (§8).
- Degrees seven and above, and curves of positive genus in those degrees, remain open.

## 12. Reproduction and receipts

Run from the project root.

```sh
uv run --offline --with sympy python3 -B attacks/checks/fable_w11_x7_nodal_sextics_check.py
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_w11_x7_nodal_sextics_check.py --stage all
uv run --offline --with sympy python3 -B attacks/checks/fable_w11_x7_nodal_sextics_check.py --selftest
```

All three exit zero. The stages are `lattice`, `enumerate`, `join`, `control`, `curves`, `primitive`, `finite` and `all`. Each stage runs under a 15-second alarm. `--checkpoint state.json` stores every finished stage atomically and `--resume` reuses stored stages after checking the pin, the verifier digest, the ground types and each stage digest. A tampered, foreign or corrupt checkpoint is rejected with exit code 2 and left untouched. The self-test exercises this round trip inside a temporary directory.

| Run | Stages | Stage time | Wall time with launcher |
|---|---:|---:|---:|
| Default | 7 of 7 | 5.83 s | 6.33 s |
| `SYMPY_GROUND_TYPES=python` | 7 of 7 | 5.40 s | 5.78 s |
| FLINT ground types, Python 3.12 | 7 of 7 | 5.15 s | 5.69 s |
| Resume of a complete checkpoint | 7 reused | 0.00 s | 0.35 s |
| Self-test | | 1.24 s | 1.57 s |

Stage times in the default run: lattice 0.41 s, enumerate 1.76 s, join 1.56 s, control 0.77 s, curves 0.37 s, primitive 0.26 s, finite 0.71 s. SymPy 1.14.0. Repeated runs varied between 4.9 s and 6.4 s.

| SHA-256 receipt | Digest |
|---|---|
| Verifier | `2f7978efc8224084e5e74a0fc9ffb7f86be9ee24b2f8d69d9dd81a64078d3ce9` |
| Results of all seven stages, identical on the three backends | `1b122576ca4e1943ca0204b818ace410e5a64cf7da57f9f308210f49da7253bf` |
| Stage `lattice` | `c8d3058c4db2ea66007d80140b3430bd9f73b510bd3ff7b17502834216701af8` |
| Stage `enumerate` | `875f0e4e3a86738196bdbf76b973b4b689650bb06369bf3d2ece615ef3c4d646` |
| Stage `join` | `948e2c2e2b52bddb127c4a094e227493f589a9b2ab415355d17aa0f60ed4ed05` |
| Stage `control` | `fe2e197177a146e177ce8d749b62bb9eb9619a00eb745dc235bbc81b0801a350` |
| Stage `curves` | `05e93a298d81c993b4149af3b256228aa3a8b9d929d0169326564ee62c674a7b` |
| Stage `primitive` | `ecb3f175bfc5ab375d63a9970b829b3cdcf78bc6f94c29bf2f11c8e9b683c187` |
| Stage `finite` | `fe57b327dd74625bbf6cc3cdecc340a61e68ec6fc9bccb853aa0093ceb956d24` |
| The 28,483 single-pairing matrices, sorted | `b8ad66f8181ca469e68388466391697eec011ea697d2b3ee5105c8f27e6f72e9` |
| The 1,176 vectors, sorted | `3b2c42e8f10080fcd38d32a4a3c3723da59e8016ffaffe8bfb4c7ae185731382` |
| The 1,029 nonplanar vectors, sorted | `a21eef3854741591ba87dfaab0c16e0c078ed670740216ea7b39a1133696c548` |
| Input: concurrent contact-divisor report | `03f7a67e178b64e54d674565e1163d2bc098e74d78fe67319fea25632d3a6a45` |
| Input: its Lean certificate | `0c0a06ac94ea1cbdc903dd31093a5500c55cf7f628c1c8545a545960f1de6d05` |

No tracked file was changed. At the time of writing the Wall 2 wiki page lists the trivial-stabilizer rows as open and gives the descent as the route. This report supersedes both statements. The correction is filed through the wiki inbox, not by editing the page. [Wall 2 page](../../wiki/pages/06-wall2-fermat-septic.md#L20-L22)
