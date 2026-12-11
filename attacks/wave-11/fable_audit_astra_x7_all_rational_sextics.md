# Cross-family audit: no rational sextic on the Fermat septic (Wave 11, Wall 2, Module #80)

**Auditor:** Fable 5.2, independent cross-family algebraic-geometry and Gate-B audit (Gate-B audit #25).
**Audited claim:** no integral nonplanar rational sextic lies on $X_7:\sum_{i=0}^3X_i^7=0$ over $\overline{\mathbb Q}$.
**Pinned base:** `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`. **Date:** 2026-12-11.

## 0. Verdict

**The all-rational-sextic exclusion on $X_7$ over $\overline{\mathbb Q}$ is `VERIFIED`.** The finite-field theorem at 29 was reproduced by an exhaustive search that shares no code with the audited one and uses no Jacobian arithmetic. Where the audited route filters candidates by three Jacobian labels, the audit decides the contact condition for every divisor by exact linear algebra. Both searches return the same 588 plane sextics as sets. Every survivor was then identified with an explicit curve of positive genus. The descent and specialization chain was re-derived step by step with no gap. The only defect found is a Gate-B hygiene breach in Module #80.

| # | Check | Verdict | One-line reason |
|---|---|---|---|
| 1 | Completeness of the 237,554,156 candidate divisors | `VERIFIED` | Projection, contact divisor, axis avoidance and all four partitions re-derived; every count recomputed two independent ways. |
| 2 | Independent exhaustive $\mathbb F_{29}$ sieve, 588 survivors, at least 54 smooth points each | `VERIFIED` | Label-free rank search finds exactly the same 588 equations; smooth affine points are 54, 90 or 94 on every one. |
| 3 | Chain $\overline{\mathbb Q}\to\mathbb Q(\zeta_7)\to\mathbb F_{29}$ and the genus bound | `VERIFIED` | No gap. The bound "genus at least three" is true and not sharp: nonplanar survivors have genus exactly 4, planar ones at least 6. |
| 4 | Rank 24, kernel 4, cokernel 19 and the mod-$p^2$ criterion | `VERIFIED` | Correct as a conditional theorem; recomputed at 29 and 71 with an explicit kernel. Its input set on $X_7$ at 29 is empty, as the report says. |
| 5 | Gate-B of Module #80 | `QUALIFIED` | All kernel gates pass (29/29 declarations axiom-free). Both `maxHeartbeats 8000000` options exceed the 1,600,000 cap, are unnecessary, and are not disclosed. |
| — | **Headline theorem** | **`VERIFIED`** | Checks 1–3; Check 5 does not touch the mathematics. |

## 1. Custody and receipts

All five audited files match the digests in the brief. `HEAD` advanced during the audit through later commits; `git diff` between the pinned base and the current tree is empty for every file consulted. No tracked file was modified, nothing was committed or pushed, and no `fable_w11_x7_*` file was read.

| Object | SHA-256 |
|---|---|
| Source TAR | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| Audited report `astra_w11_x7_pa4_and_p29_sieve.md` | `03f7a67e178b64e54d674565e1163d2bc098e74d78fe67319fea25632d3a6a45` |
| Audited verifier `astra_w11_x7_pa4_and_p29_sieve_check.py` | `8e797eae6a67019921f98306f085f8472372d45906eb2111ef7d384be3d3e8e3` |
| Module #80 `Wave11_Wall2_X7_QuadricSextics_And_Rigidity.lean` | `0c0a06ac94ea1cbdc903dd31093a5500c55cf7f628c1c8545a545960f1de6d05` |
| Module #80 compiled object | `bcdac758f13ecf984fc24292e1074a3c0664f57106b3e76e9d868c50c0834780` |
| Descent audit `carbon_audit_astra_w10_x7_m72.md` | `c9df3fa959b10c3a3db22de2853d980ff64ec3c211d022cdde4210554241f176` |
| Archive `FourTermEquation.lean` | `d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e` |
| This audit's verifier `fable_audit_astra_x7_p29_check.py` | `e4c236b8fbda8f78e2b4749d6ae0afe5dd241cb8ca15e31f08e63678c08106a7` |
| Its `results_sha256` | `c8e800c805effaba1472b0c9feec06e1577ea33df2355475b235bcf689591986` |
| The 588 normalized coefficient rows, sorted | `3faa22876214fb3b7126b63147661607e242fd269b85d804ce1e66f5c6f28da3` |

The audited verifier replays with exit 0 under both ground types (6.8 s and 6.2 s) and prints its stated `results_sha256=60e9ee696db9b51bbcf0030f3cdef7887f584b1098455d086c75c2b63e6396f6`.

The independent verifier runs in **3.5 s to 4.1 s** wall time (9.0 s to 9.3 s CPU) over repeated runs, and its selftest in 4.5 s to 4.7 s, each under one `signal.alarm(15)` and inside a `tempfile.TemporaryDirectory()`. The five stage digests and the result digest are identical under Python ground types, which are the default in this environment and are also forced by `SYMPY_GROUND_TYPES=python`, and under flint ground types. The options were exercised on the final file: `--stage survivors --checkpoint` computes the sieve it depends on, `--resume` reuses both stages and returns the same result digest as a clean run, an existing checkpoint is refused without `--resume`, and a missing one is refused with it.

```sh
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_astra_x7_p29_check.py
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_astra_x7_p29_check.py
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_astra_x7_p29_check.py --selftest
```

| Stage | Content | Digest |
|---|---|---|
| `custody` | Five file digests, ten Lean rows, heartbeat options | `47eb6a3f382336e0a2d974cad93e2e9e0341a28e57a959cc0d7c3212dfa3f0bf` |
| `counts` | Jacobi sums, closed points, search space, lines, Picard number | `e8bd8fa19c6459f033b67c759480b7338bd37bcd7d0efc01eb862583e2af2638` |
| `sieve` | Label-free exhaustive search in C11 | `17b6e769c463057cc57a60624a82fcf4010ac014aff572a4eecea3283c266cd9` |
| `survivors` | Python contact proofs, closed forms, smooth points, Lean rows | `a17743714783e7010cc70aa0b7c681876ece60a77c2a3db372937deb7274490a` |
| `lifting` | Jacobian ranks and mod-$p^2$ lifts on the comparison septic | `221028e952b57b76b0ba98c5555c53c3a4ac8e334e88bad595f5e110165dcde9` |

## 2. Check 1 — the search space is complete: `VERIFIED`

Write $k=\mathbb F_{29}$, $B:x^7+y^7=1$ and $\pi$ for projection from $[0:0:0:1]$. Each step of the reduction in [Section 1 of the report](astra_w11_x7_pa4_and_p29_sieve.md#L15-L27) was attacked separately.

1. **Projection centre, inseparability, degree above one.** The centre is off $X_7$, so $\pi$ is finite and $\deg(C\to\pi C)\cdot\deg\pi C=6$. The function field of $X_7$ is obtained from that of the plane by adjoining $w$ with $w^7=x^7+y^7-1$. As $\mu_7\subset k$ and $7\ne29$, restriction to $C$ gives a Kummer extension of degree 1 or 7, always separable. Degree 7 would make $6$ a multiple of $7$. So $C\to D$ is birational in characteristic 29, for planar and nonplanar $C$ alike.
2. **Contact divisor at singular points.** The seven deck translates of $C$ are distinct, and $\pi^*D$ is their sum as Cartier divisors. The deck group fixes the ramification curve pointwise, hence $D|_B=7E$ with $E=C|_{X_3=0}$ of degree six. No smoothness of $C$ or $D$ is used. A sextic with $D|_B=7E$ is unique up to a scalar, since a nonzero sextic cannot vanish on the septic $B$. The native core asserts a one-dimensional kernel at every survivor.
3. **Coordinate vertices, edges and Fermat-line points.** The four coordinate vertices are not on $X_7$. A point of $X_7$ on a coordinate edge has two vanishing coordinates and lies on seven lines that fill its tangent plane section. An integral curve through it other than those lines would meet that plane with multiplicity at least $7>6$. So $E$ avoids all 21 points of $B$ with a vanishing coordinate. Everywhere else the multiplicity of $C$ at a point, or its position on Fermat lines, plays no role: $E$ is the scheme-theoretic intersection of $C$ with the plane $X_3=0$, of degree six with multiplicities, and every multiplicity pattern is in the search space by item 5.
4. **No degree-one places.** The seventh powers in $k^*$ are $1,12,17,28$ and no two sum to 1. The torus of $B$ has no $k$-point, which leaves the partitions $2+2+2$, $3+3$, $4+2$ and $6$.
5. **Repeated places.** The counts $\binom{492}{3}$ and $\binom{8331}{2}$ are multiset counts, and the contact conditions are imposed to order $7m$ at a place of multiplicity $m$. The independent search tests $2P+Q$, $3P$ and $2P$ explicitly. *Finding:* no survivor has a repeated place; all 588 contact divisors are reduced.
6. **Counts.** The torus point counts over $\mathbb F_{29^n}$, $n\le6$, were recomputed from the thirty Jacobi sums in exact arithmetic in $\mathbb Z[\zeta_7]$ and checked against direct enumeration for $n\le3$. Möbius inversion gives 490, 8,330, 171,402, 4,094,832 and 99,140,181 closed points of degrees 2 to 6. The C core lists the places of degrees 2, 3 and 4 one by one and finds the same numbers. The total is $19{,}728{,}380+34{,}698{,}615+83{,}986{,}980+99{,}140{,}181=237{,}554{,}156=49\cdot4{,}848{,}044$. [Counts stage](../checks/fable_audit_astra_x7_p29_check.py#L1283-L1350)
7. **Orbit reductions.** The diagonal group $\mu_7^2$ acts freely on places of each degree, which the core asserts orbit by orbit. For degree six, the relative norm pairs $(U,V)$ of the report were re-derived: a valid pair corresponds to one conjugate pair $\{\lambda,\lambda^{29^3}\}$ with $\lambda=x^7$ of exact degree six, and $49\cdot2\cdot6{,}069{,}807/6=99{,}140{,}181$ recovers the independent place count. The 18 operations are induced by plane automorphisms defined over $k$ and by Frobenius, so they preserve the contact property. The core finds the same 337,593 orbits and re-tests every member of the contact orbit directly. [Degree-six stratum](../checks/fable_audit_astra_x7_p29_check.py#L702-L796)

## 3. Check 2 — independent re-implementation of the sieve: `VERIFIED`

### 3.1 Method

For an effective divisor $D$ on the torus let $K(D)$ be the space of sextics in $k[x,y]$ vanishing to order $7m_P$ at each place $P$ of $D$. Then $E$ is a contact divisor exactly when $K(E)\ne0$, and $K(E)\subset K(D)$ for $D\le E$. The search decides $K(E)\ne0$ for every $E$ by exact rank computations over $k$. It never forms a divisor class, a quotient curve or a label, so the three Jacobian tests of the report are absent from its trust base. Local expansions use $x=x_0+t$ and the linear recursion from $7cy'=c'y$, $c=1-(x_0+t)^7$; the report uses $x=x_0(1+h)$. The field moduli differ from the audited ones. [Native core](../checks/fable_audit_astra_x7_p29_check.py#L99-L889)

| Partition | Exhaustive work | Hits | Divisors |
|---|---|---:|---:|
| $2+2+2$ | 10 orbit representatives $\times$ 490 second places, doubled place included: 4,900 pairs, 454 with $K\ne0$; each extended by all 490 places: 222,460 triples | 12 | 98 |
| $3+3$ | all 8,330 kernels $K(Q)$ have dimension 7; 170 doubled places and 1,415,930 pairs (representative, $Q$) | 8 | 196 |
| $4+2$ | 3,498 representative quartic places, 270 with $K\ne0$; each with all 490 quadratic places: 132,300 pairs | 3 | 147 |
| $6$ | 6,069,807 valid norm pairs in 337,593 orbits; 337,602 rank tests | 9 | 147 |

Each row covers its whole stratum: every divisor has a diagonal translate whose first place is a representative. The hits expand under $\mu_7^2$ to **98, 196, 147 and 147 distinct sextics, 588 in total**. [Coverage identities](../checks/fable_audit_astra_x7_p29_check.py#L1450-L1495)

### 3.2 Agreement with the audited output

During the audit the audited native core was run unmodified. Its 441 mixed equations equal the 441 survivors of the first three partitions as sets, and the orbit of its degree-six representative under the coordinate permutations and $\mu_7^2$ equals the 147 survivors of the last. Both lists of 588 normalized rows have SHA-256 `3faa2287…8da3`. Inside the deliverable verifier the same conclusion is reached without running audited code: the ten rows stored in Module #80 lie in the independent survivor set, and their orbit under the diagonal group and the coordinate permutations is all of it. The independent set is closed under the coordinate permutations although the mixed strata never used them. [Lean rows and symmetry closure](../checks/fable_audit_astra_x7_p29_check.py#L1817-L1835)

### 3.3 Controls against a wrong core

* **Python re-proof of every hit.** For each of the 25 distinct native records Python recomputes, with its own field arithmetic and the binomial series for $(c(t)/c(0))^{1/7}$, that the sextic vanishes to order exactly $7$ at each support place, that each support point has the stated degree, and that the places are distinct. [Contact proof](../checks/fable_audit_astra_x7_p29_check.py#L993-L1066)
* **Raw rows at generic places.** At 24 sampled places of degrees 2, 3, 4 and 6 (48 in the selftest) every native condition row equals the Python expansion entry by entry. This guards against false negatives away from the survivors.
* **Closed forms.** The 588 survivors are constructed a second time from formulas, with no search (Section 3.5). Each stratum therefore contains known contact divisors that the search had to find, and found.
* **Selftest (31 controls).** Direct $2+2+2$ search without the sub-divisor filter on all ten orbits; direct $3+3$ tests against the kernel shortcut on 83,290 pairs; both rank routes on 18,018 degree-six places; two different shardings; a perturbed coefficient, a raised contact order, a wrong partition, an off-curve point, a reducible modulus, a modified audited file and tampered checkpoints are all rejected. [Selftest](../checks/fable_audit_astra_x7_p29_check.py#L2044-L2141)

A diagnostic count of the independent core is explained rather than left as noise. In the degree-six stratum 597 representatives have dependent five-jet conditions, against about 14 expected for random matrices. Places with $U=1$ and their images are invariant under a reflection of the plane, and the 16-dimensional space of invariant sextics then meets only 15 conditions. Every such representative proceeds to the full 42-row test.

### 3.4 Line-by-line reading of the audited core

The audited C core and its Python driver were read completely. No off-by-one error, overflow, arithmetic error or skipped branch was found. The points that needed an argument are these.

* **Integer ranges.** Field elements are base-29 digit strings in 32-bit integers. The largest value is $29^6-1=594{,}823{,}320<2^{31}$, the positional weight in the digit loops ends at $29^6$, and the Jacobian hash key stays below $3\cdot29^6+29^6<2^{32}$ in an unsigned word. The table holds $343\cdot71=24{,}353$ classes in 65,536 slots.
* **Place enumeration.** A place is listed once, at the smallest conjugate of $x$, and only when $x$ has full degree. This loses nothing: $B\to\mathbb P^1_x$ is a $\mu_7$-cover with $\mu_7\subset k$, so residue degrees are 1 or 7 and $x$ generates the residue field of every place of degree below 7. The same fact, applied to the three quotient maps, justifies the label routine returning class zero when the quotient coordinate lies in a proper subfield: the image place still has full degree, so its points pair off under the hyperelliptic involution.
* **Multisets.** The mixed loops run over $i\le j\le h$ and over $i\le h$, so repeated places are included. Multiplicity is read from adjacent equal pointers and gives $7m$ jets, with arrays sized for $m\le3$.
* **Filter structure.** The three Jacobian labels only select candidates: 21,413, 1,911 and 294 mixed divisors and 10 sextic-place representatives reach the exact rank test, which is computed with two different local parameters that must agree. A label error could therefore only lose divisors. The label-free search of Section 3.1 excludes that.
* **Degree six.** Skipping pairs with $U,V\in k$ removes exactly $\lambda\in\mathbb F_{29^2}$, and the nonsquare discriminant removes $\lambda\in\mathbb F_{29^3}$. The seventh-root exponent $(3\cdot29^3+4)/7=10{,}453$ is correct and the root is checked. The first label is taken at an arbitrary seventh root of $\lambda(1-\lambda)$, which is harmless because a zero label is invariant under the automorphisms of the quotient.

### 3.5 The survivors, identified

**Planar family, 441 sextics.** Let $P$ be one of the 21 flexes of $B$ with a vanishing coordinate, $T$ its tangent, and $G=x^7+y^7-z^7$. Every line through $P$ other than $T$ has an equation $\ell$, unique up to a seventh root of unity, with $T\mid G-\ell^7$. For the 21 lines through $P$ that contain no other flex,
$$F_{P,\ell}=\frac{G-\ell^7}{T}$$
is a sextic with $\operatorname{div}(F|_B)=7(\ell\cdot B)-7P=7E$, $E=\ell\cdot B-P$ on the torus. Of the other eight lines, seven pass through two further flexes and one is a coordinate axis. On $X_7$ this is the residual sextic of the plane $w=\ell$ through a Fermat line, and the seven choices of $\ell$ give its seven deck translates. The $21\cdot21=441$ sextics are exactly the survivors with collinear support. [Planar family](../checks/fable_audit_astra_x7_p29_check.py#L1549-L1577)

**Nonplanar family, 147 sextics.** Let $p_j=\sum X_i^j$. Newton's identities in four variables give, with $p_2=ap_1^2$ and $p_3=bp_1^3$,
$$p_7=\tfrac{7}{24}(3a+2b+1)\,p_1^3p_4+\alpha(a,b)\,p_1^7,\qquad \alpha\bigl(a,-\tfrac{3a+1}{2}\bigr)=-\tfrac18\bigl(7a^3-7a^2-7a-1\bigr).$$
Hence for each root $a$ of $7a^3-7a^2-7a-1$ and $b=-(3a+1)/2$ the complete intersection
$$C_a=\{p_2=ap_1^2,\ p_3=bp_1^3\}\subset\mathbb P^3$$
**lies on $X_7$**, in characteristic zero and in every characteristic other than 2, 3 and 7. The cubic is irreducible of discriminant $56^2$ with root $(1+6c+2c^2)/7$, $c=\zeta_7+\zeta_7^{-1}$, so $C_a$ is defined over $\mathbb Q(\zeta_7)^+$. A singular point of $C_a$ would have at most two distinct coordinates, because the two gradients are proportional only if all four coordinates are roots of one quadratic. The types $(4,0)$ and $(2,2)$ would force $a=\tfrac14$ and $a=-\tfrac16$, and the type $(3,1)$ a common root of the cubic and a resultant that is coprime to it. So $C_a$ is a smooth, hence connected, nonplanar curve of degree 6 and **genus 4** on a smooth quadric. Modulo 29 the roots are 16, 17, 26, the same exclusions hold, and each $C_a$ has exactly 54 $k$-points. The projections of the three curves and their diagonal twists are exactly the 147 survivors with noncollinear support: 98 of type $2+2+2$ and 49 of type $3+3$. [Symmetric curves](../checks/fable_audit_astra_x7_p29_check.py#L1580-L1660)

### 3.6 Smooth points and the questions in the brief

| Family | Sextics | Smooth affine $k$-points | Smooth $k$-points at infinity | Singular affine $k$-zeros |
|---|---:|---:|---:|---:|
| Nonplanar | 147 | 54 | 0 | 0 |
| Planar | 147 | 90 | 0 | 0 |
| Planar | 294 | 94 | 0 | 0 |

All 588 equations were evaluated individually, not only orbit representatives. The minimum is 54, as claimed. This matches the report's 147, 147 and 148 on its 442 emitted equations. [Point counts](../checks/fable_audit_astra_x7_p29_check.py#L1801-L1815)

*Could fewer smooth points suffice or mislead?* For genus zero 31 points already contradict the 30 points of $\mathbb P^1_k$; 54 is needed only for the stronger genus statement. A smooth $k$-point of an integral plane curve lifts to exactly one $k$-point of the normalization, so the count is a lower bound in every case.
*Could an inseparable or higher-degree projection cheat?* No, by item 1 of Section 2.
*Are the survivors really curves on the surface?* Yes. Each diagonal orbit has a member that restricts to an irreducible sextic polynomial on a $k$-line, so every survivor is irreducible over $k$, and its smooth $k$-points make it geometrically integral. With the closed forms this gives the exact list: **$X_7\otimes k$ carries exactly $588\cdot7=4116$ geometrically integral sextics defined over $k$, 3,087 planar and 1,029 nonplanar.** The theorem at 29 is therefore not vacuous: it separates genus zero from curves that exist.

## 4. Check 3 — the chain to characteristic zero: `VERIFIED`

| Step | Statement | Audit |
|---|---|---|
| a | Nonplanar integral sextic: $p_a\le4$ (Castelnuovo), $C^2=2p_a-20\le-12$ | Recomputed. |
| b | $\rho(X_7)=91$ and the 147 lines, all defined over $K=\mathbb Q(\zeta_7)$, span a lattice of rank 91 | Character count $1+90$ and Gram rank 91 recomputed; every line meets 26 others. |
| c | $\sigma(C)\equiv C$ and $C\cdot\sigma(C)=C^2<0$ force $\sigma(C)=C$; $C$ descends to $K$ | Correct. No rational point on the normalization is needed. |
| d | 29 splits completely in $K$; the flat closure has a Cartier special fibre of degree 6 whose components are rational | Correct; $X_7$ is smooth at 29. |
| e | Every line on $X_7\otimes\overline{\mathbb F}_{29}$ is one of the 147 | Re-derived: $\binom7j\not\equiv0$ for $j\le3$ makes up to four distinct seventh powers of linear forms independent. |
| f | No integral rational curve of degree 2 to 5 over $\overline{\mathbb F}_{29}$ | Re-derived in full; see the paragraph below the table. The case $7e\ge29$, where a vanishing Wronskian no longer gives a relation with constant coefficients, is covered. |
| g | A limit made only of lines is impossible | Correct: its lift would meet $C$ in $C^2<0$. |
| h | The special fibre is one geometrically integral rational sextic over $\mathbb F_{29}$, contradicting the finite-field theorem | Correct. The finite-field theorem covers planar and nonplanar fibres, every $p_a$, every containing quadric or cone, and arbitrary singularities. |

**Step f in characteristic 29.** Let $f=(f_0,\dots,f_3)$ parametrize a rational curve of degree $e\le6$ that is not a line, and put $g_i=f_i^7$, so $\sum g_i=0$. No two $f_i$ share a root $r$: otherwise $f_2^7+f_3^7=\prod_{\varepsilon^7=-1}(f_2-\varepsilon f_3)$ would vanish at $r$ to order at least 7, while exactly one factor vanishes there, and it is nonzero of degree at most $e$. If the Wronskian $W(g_0,g_1,g_2)$ is nonzero, then $(f_0f_1f_2f_3)^5$ divides it and $20e\le21e-6$, so $e=6$. If it vanishes and the $g_i$ are dependent over the constants, the classical argument applies and the curve is a line. Otherwise there is a primitive relation $\sum a_i(t^{29})g_i=0$. Specializing its coefficients at $r^{29}$ gives a nonzero element of $V=\langle g_0,g_1,g_2\rangle$ that vanishes at $r$ to order at least 29. Let $r$ be a root of $f_0$ of multiplicity $m$. The elements of $V$ vanishing at $r$ form a two-dimensional space, which contains elements of at most two distinct orders at $r$. It contains $g_0$ of order $7m$, the element of order at least 29, and $g_j-cg_l$ for two indices with $f_j(r)f_l(r)\ne0$, of order between 1 and $e$. Hence $7m\ge29$ and $m\ge5$ at every root of every $f_i$, so $e\ge5$ and $f_i=c_iL_i^e$ with four distinct linear forms. Four distinct powers $L_i^{7e}$ are independent because $\prod_{j\le3}\binom{7e}{j}\equiv2,4\pmod{29}$ for $e=5,6$. This contradicts $\sum c_i^7L_i^{7e}=0$, so the Wronskian is nonzero and $e=6$.

The cases listed in the brief need no separate treatment. Arithmetic genus 1 to 4, smooth quadrics, cones and singular reductions all end in step h, because the finite-field theorem makes no hypothesis on the embedding. Planar rational sextics over $\overline{\mathbb Q}$ are outside the descent, since $C^2=0$ there, and are excluded by the earlier plane-pencil classification. [Descent and reduction](../wave-10/astra_w10_x7_sextics_c2_c4_nodal.md#L57-L79) · [Earlier audit of the chain](../wave-10/carbon_audit_astra_w10_x7_m72.md#L67-L74) · [Plane pencil](../wave-08/webui_audit_w8_part1_carbon.md#L137-L146)

**Sharpening of the genus claim.** "Every geometrically integral degree-six curve over $\mathbb F_{29}$ on $X_7$ has geometric genus at least three" is correct. The exact statement is stronger: the nonplanar ones are smooth of genus 4, and the planar ones have genus at least 6 by the Weil bound at 90 points. The 147 noncollinear survivors are thus excluded as rational curves by an argument that needs no point count.

**What the genus-four curves mean for the record.** The curves $C_a$ and their 343 diagonal twists are distinct in characteristic zero, since their reductions are. So $X_7$ carries at least 1,029 smooth nonplanar sextics of genus 4 over $\overline{\mathbb Q}$. They do not contradict the audited theorem, which is about geometric genus zero, and they do not contradict the canonical statement that no integral nonplanar curve of degree at most five exists. They do solve the equation $\sum X_i^7=QA_5+G_3B_4$ posed for $p_a=4$ in [the hindsight table](astra_w11_full_hindsight_rereview.md#L158-L169): solutions exist, and the ones found here are smooth. The curated Wall 2 page at the current head already records three orbits of 343 smooth genus-four space sextics, from a separate characteristic-zero classification. The source files of that classification were not read for this audit. The derivation here is independent of it: the curves appear as the noncollinear survivors of the sieve at 29 and are then written in closed form. This audit does not establish that these are all the non-rational sextics over $\overline{\mathbb Q}$.

## 5. Check 4 — rank 24, kernel 4, cokernel 19: `VERIFIED`

The statement in [Section 5 of the report](astra_w11_x7_pa4_and_p29_sieve.md#L94-L106) is a conditional theorem and is correct. For a basepoint-free immersion $f:\mathbb P^1\to X$ of degree 6 into a septic smooth along $f$, $f^*T_X\cong\mathcal O(2)\oplus\mathcal O(-20)$. The Euler and tangent sequences give kernel $1+h^0(\mathcal O(2))=4$, rank $28-4=24$ and cokernel $h^1(\mathcal O(-20))=19$. Taylor expansion gives the lifting criterion $\operatorname{rank}[J_f\mid-r]=24$.

The independent stage rebuilds the comparison septic $X_0^6X_2-X_0^2X_1^5+(X_0X_3-X_1X_2)X_3^5$ and $f=[1:t:t^5:t^6]$, differentiates the form mechanically, and finds the gradient $(4t^5+t^{36},-5t^4-t^{35},1-t^{31},t^{30})$ of the report and of the Lean fixture. At 29 and 71:

* rank 24, kernel 4, cokernel 19;
* the kernel is spanned by $f$, $f'$, $tf'$ and $t^2f'-6tf$, which lie in it over $\mathbb Z$ and are independent modulo both primes — scaling and the three source motions, as the theory predicts;
* rows 12 to 29 of the Jacobian vanish, and exactly the 23 monomials $t^n$ with $n\in\{0,\dots,10\}\cup\{30,\dots,41\}$ lie in the image;
* deforming the surface by $pX^e$ gives a lift modulo $p^2$ exactly when the residual is soluble: $X_0^7$ and $X_0^5X_1X_2$ lift and the corrected maps were substituted and vanish modulo $p^2$; $X_0^4X_2^3$ (residual $t^{15}$, the report's example) and $X_3^7$ (residual $t^{42}$) are obstructed with augmented rank 25;
* the Fermat line $[1:-1:t:-t]$ has rank 4, kernel 4 and cokernel 4, matching $3e+1$ at $e=1$.

[Lifting stage](../checks/fable_audit_astra_x7_p29_check.py#L1920-L1972)

Scope, already stated in the report and repeated here so that it is not over-read: on $X_7$ at 29 no rational sextic map exists, so the theorem has no instance there; the numerical ranks belong to a comparison septic; the 19 obstructions bound nothing probabilistically; the classification at 71 is open.

## 6. Check 5 — Gate-B audit #25 of Module #80: `QUALIFIED`

Command, unchanged file: `python3 tools/lean_4341_toolkit.py compile --timeout 180` with the module path.

| Gate | Result |
|---|---|
| Compile | exit 0 in 5.611 s |
| Errors / warnings | **0 / 0** |
| `leanchecker -v` replay | **exit 0** in 5.953 s |
| Stored-declaration audit by `Lean.collectAxioms` | exit 0 in 1.632 s; **29 declarations**: 4 theorems, 12 definitions and abbreviations, 13 compiler auxiliaries |
| `#print axioms` on the 4 theorems | no axioms |
| Declarations depending on any axiom | **0 of 29** |
| `sorryAx` / custom axioms / archive `.statement` dependencies | **0 / 0 / 0** |
| Imports | `Init` only, so the tag is `[lean-helper]` |
| Positive `sorryAx` control | not applicable: 0 archive imports, 0 controls required. A scratch module importing `FourTermEquation` was audited to confirm the harness is live: it reports `sorryAx` (1 of 1). |
| Compiled object | `bcdac758…4780`, equal to the report's receipt |
| `maxHeartbeats` positive and at most 1,600,000 | **FAIL**: `8000000` at [L52](../lean_direct/Wave11_Wall2_X7_QuadricSextics_And_Rigidity.lean#L51-L53) and [L105](../lean_direct/Wave11_Wall2_X7_QuadricSextics_And_Rigidity.lean#L104-L106) |
| `maxRecDepth` | 12000 twice; required only by `comparison_jacobian_minors` |

**Finding F1 (hygiene, no mathematical effect).** Both heartbeat options are five times the cap, and the report does not mention them. They are also unnecessary: scratch copies with `1600000`, with `200000`, and with both options deleted compile, replay and audit identically (exit 0, 29 declarations, no axioms). Deleting the two lines restores compliance without touching a proof. Removing `maxRecDepth` instead fails at `comparison_jacobian_minors` only.

**What the kernel proves, and what it does not.**

| Statement | Where it is established |
|---|---|
| Each of ten explicit plane sextics has at least 31 distinct smooth affine $\mathbb F_{29}$-points; $31\le n\le30$ is absurd | Lean kernel (`ten_smooth_point_certificates`, `rational_point_count_clash`) |
| $(1+z)^7$ has coefficients $1,7,21,35,35,21,7,1$ | Lean kernel |
| The comparison Jacobian has a $24\times24$ minor equal to 24, four explicit kernel vectors with a minor 6, and a zero row 15 | Lean kernel |
| The ten rows are the contact sextics, and they represent all 588 | Python and C; reproduced here. The independent verifier confirms that the ten rows lie in its survivor set, that their listed codes are the first 31 smooth points, and that their symmetry orbit is the whole set. |
| At least 54 smooth points (genus 1 and 2 excluded) | Python; reproduced here on all 588 |
| The enumeration of 237,554,156 divisors | C and Python; reproduced here by a different method |
| Projection, contact divisor, descent, specialization, Wronskian | Paper argument; re-derived in Sections 2 and 4 |

The report's formal-scope paragraph states this boundary accurately. The kernel certificate is sufficient for the genus-zero conclusion on the ten rows and for nothing beyond them.

## 7. Findings

| ID | Severity | Finding | Action |
|---|---|---|---|
| F1 | Gate-B hygiene | `maxHeartbeats 8000000` twice in Module #80: above the 1,600,000 cap, unnecessary, undisclosed. | Delete both options. |
| F2 | Informational | The genus bound at 29 is not sharp: genus exactly 4 for nonplanar and at least 6 for planar curves; all 588 contact divisors are reduced; the survivors are exactly 441 residual plane sextics and 147 projections of the curves $C_a$. | Record the sharper statement. |
| F3 | Informational | $X_7$ carries at least 1,029 smooth nonplanar genus-4 sextics over $\overline{\mathbb Q}$, given here in closed form. The theorem excludes rational sextics, not nonplanar sextics. | None. The curated Wall 2 page already says that only the lines have geometric genus at most two; this audit confirms the count by a different route. |
| F4 | Informational | The lifting theorem has no instance on $X_7$ at 29 and is demonstrated on a comparison septic. Disclosed by the report. | None. |
| F5 | Informational | The Lean module certifies finite facts about ten rows; the theorem is a paper and computer proof. Disclosed by the report. | None. |

No finding weakens the headline theorem. The trust base of the headline is: the published Picard number of the Fermat septic, Castelnuovo's bound, specialization of rational curves, the Weil bound, and two exhaustive computations at 29 that agree, share no code and differ in method: a Jacobian filter followed by a contact test, against a direct rank search.
