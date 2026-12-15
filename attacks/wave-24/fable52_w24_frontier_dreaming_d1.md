# Frontier-aware dreaming seat d1 · The integers one place at a time

**Status: complete for handback, 5-Bucket v2.** One lineage; nothing below has been independently audited.

Seat: Wave 24, frontier-aware dreaming seat `d1`, Rule 10 self-directed. Model family: Fable. One lineage, no independent audit of anything below.

## 0. Scope, provenance and conventions

**Classification.** Operator-authorized frontier-aware seat under Governance §6.2. The work lies in the informed slice and is outside independent-discovery credit.

**Read.** The 41 files of `statements_only/` (fourteen small files in full, eight mid-size files in full, six large files by their list of definitions, the rest by name and ledger row only), `STRENGTH_LEDGER.md` through a line filter, `tools/OBSTRUCTIONS.json`, the header of the optional passive feed (it had no entries), `tools/LANE_COMPLETION_SCHEMA.md`, the schema part of `tools/land_result.py`, two lines of `tools/OPERATIONAL_PROTOCOLS.md`, and research-memory packs (one `research_context.py` query and thirteen `ee search` lookups, all displayed through the same line filter). `attacks/wave-20/ACTIVE_ERRATA.md` was read only through the rows quoted in those packs.

**Not read.** None of the barred paths listed in the next paragraph, with one mechanical deviation that is recorded under Custody in §9. No `[ext:...]`-tagged item was used, so no tag is carried.

The barred paths of the brief are `attacks/wave-23/fable52_w23_track2_dreaming_e5r6.md`, every `private-archive` directory, `private-archive` and every blind or clean-room seat directory; the feed is `private-archive`.

**No builds, no upstream code, no tracked file edited, no commit.** Helper scripts are in the seat's scratch directory `w24_frontier_dreaming_d1/` and are named where used. They use Python with NumPy and a local PARI 2.17 binary.

**Status tags.** `theorem` (proved here in full), `cited` (a published theorem quoted from memory, with the author named; not checked against a source in this seat), `numeric` (finite computation, script named), `conjecture`, `heuristic`, `sketch`, `abandoned`.

**Notation.** For coprime nonzero integers with $a+b=c$ put $x=a/c$, so $1-x=b/c$. $h(x)=\log\max(|a|,|c|)$ is the logarithmic height, $\operatorname{rad}(m)$ the product of the primes dividing $m$. For a number field $K$, $\operatorname{rd}(K)=|d_K|^{1/[K:\mathbb Q]}$ is the root discriminant.

## 1. The proposal in brief

The idele class group of $\mathbb Q$ is $\mathbb R_{>0}\times\prod_p\mathbb Z_p^{\times}$. Each factor is a one-parameter group $\Gamma_v$, one for every place $v$. At a finite place $p$ the theory of modules over $\Gamma_p$ is Iwasawa theory. In it the analogues of the three L-function statements of the archive (Rows 04, 10, 20) are either theorems or have no analogue, and a Riemann–Hurwitz formula holds for field extensions. The proposal is to read the 41 statements as the archimedean member of this family:

> **Dream.** For each place $v$ there is one package $(\Gamma_v,\ \deg_v,\ X_v)$: a one-parameter group, a degree for primes, and a module $X_v(M)$ for every arithmetic object $M$. Its characteristic element is the $v$-adic L-function. Its rank is a genus. Its Bockstein at the fixed point is a height pairing. The 41 statements are assertions about the package at $v=\infty$, where $\Gamma_\infty=\mathbb R_{>0}$, the characteristic element is the completed complex L-function and the genus is a logarithmic discriminant.

What this seat adds to that picture, in order of firmness:

1. **Two Hurwitz inequalities (§3, theorem).** Mason–Stothers over a function field is the combination of two Riemann–Hurwitz statements on the pulled-back Fermat cover: one for the cover of the source curve, which sees only the radical, and one for the map to the Fermat curve, which sees the height. The first is available in any theory with an Euler characteristic. The second fails for inseparable maps and so cannot follow from a module with Frobenius alone.
2. **The same split over $\mathbb Q$ (§4, theorem).** The first inequality is an exact formula for the root discriminant of the Fermat fibre field $K_r(x)=\mathbb Q(\zeta_r,x^{1/r},(1-x)^{1/r})$: its tame part is the radical and its wild part at $r$ is the Fermat-quotient condition at $r$. The abc inequality is equivalent, with explicit transfer of constants, to the lower bound $\log\operatorname{rd}(K_r(x))\ge(1-o(1))\,h(x)$ as $r\to\infty$.
3. **No finite genus (§5.1, theorem, elementary).** $h(x)-\log\operatorname{rad}(abc)$ is unbounded, by an explicit family, so no theory of this kind can have a Riemann–Hurwitz inequality with a constant error.
4. **Height as a Hodge number (§5.2, theorem, classical argument).** Over a complex function field Szpiro's inequality with constant 6 is the statement $h^{2,0}+h^{0,2}\le\operatorname{rank}$ for the module of the elliptic curve: the conductor is the rank and the height is the outer Hodge number.
5. **Fermat quotients are not the differential (§6, theorem in $\mathbb F_q[t]$, numeric over $\mathbb Z$).** In $\mathbb F_q[t]$ the local Fermat quotients are the reductions of $d/dt$, and the Wieferich places of a squarefree $f$ of degree prime to the characteristic have total degree $\deg\operatorname{rad}(f)-1$. Over $\mathbb Z$ the corresponding law would make the Wieferich mass of $n$ equal to $\log\operatorname{rad}(n)+O(1)$. A test on $2\le n\le5000$ and primes below $2\cdot10^6$ gives slope $-0.016\pm0.091$ against the predicted $+1$, and agrees with independent uniform Fermat quotients in mean, variance, count and growth.
6. **Shadows at $p$ (§2 and §7, cited, one instance computed).** A table of the package at $p$, at $\infty$ and over a function field, and a reading of the 41 rows against it. The items at $p$ are published theorems quoted from memory. One of them, an instance of Kida's formula for $p=3$, was confirmed by exact computation for eight primes.

None of this proves or closes a row, and §9 says plainly that the proposal does not meet the common-mechanism obstruction. §8 lists further ideas with what would confirm or kill each.

## 2. The package at a place

### 2.1 Degree of a prime at a place

For a place $v$ of $\mathbb Q$ put $\Gamma_\infty=\mathbb R_{>0}$ and $\Gamma_p=\mathbb Z_p^{\times}$. A prime $\ell\ne v$ has an image $\ell\in\Gamma_v$. Define $\deg_v(\ell)$ as the covolume of the closed subgroup generated by $\ell$: for $v=\infty$, with Haar measure $dt/t$, it is $\log\ell$; for $v=p$ it is the index $[\mathbb Z_p^{\times}:\overline{\langle\ell\rangle}]$.

**Lemma 2.1** (theorem). Let $p$ be an odd prime and $\ell\ne p$ a prime. Let $f$ be the order of $\ell$ modulo $p$ and $s=v_p(\ell^{p-1}-1)\ge1$. Then
$$\deg_p(\ell)=\frac{p-1}{f}\,p^{\,s-1},$$
and this is the number of primes of $\mathbb Q(\mu_{p^\infty})$ above $\ell$. The number of primes above $\ell$ in the cyclotomic $\mathbb Z_p$-extension $\mathbb Q_\infty$ is $p^{\,s-1}$. In particular $\ell$ splits completely in the first layer of $\mathbb Q_\infty$ if and only if $\ell^{p-1}\equiv1\pmod{p^2}$, that is, if and only if $p$ is a Wieferich prime for the base $\ell$.

*Proof.* $\mathbb Z_p^{\times}=\mu_{p-1}\times(1+p\mathbb Z_p)$ and $\ell=\omega(\ell)\langle\ell\rangle$ with $\omega(\ell)\in\mu_{p-1}$ of order $f$. Since $p-1$ is a $p$-adic unit, $v_p(u^{p-1}-1)=v_p(u-1)$ for $u\in1+p\mathbb Z_p$, so $v_p(\langle\ell\rangle-1)=v_p(\ell^{p-1}-1)=s$ and the closure of $\langle\ell\rangle^{\mathbb Z}$ is $1+p^s\mathbb Z_p$. The two factors have coprime (pro)orders, so the closure of the group generated by $\ell$ is $\langle\omega(\ell)\rangle\times(1+p^s\mathbb Z_p)$, of index $\frac{p-1}{f}p^{s-1}$. The extension $\mathbb Q(\mu_{p^\infty})/\mathbb Q$ is unramified at $\ell$ with Galois group $\mathbb Z_p^{\times}$, and the decomposition group at $\ell$ is the closed subgroup generated by the Frobenius $\ell$. The number of primes above $\ell$ is its index. For $\mathbb Q_\infty$ project to $1+p\mathbb Z_p$. $\square$

So the Wieferich condition has two readings. With $\ell$ as a function and $p$ as a point it says that the Fermat quotient of $\ell$ vanishes at $p$ (§6). With $\ell$ as a point and $p$ as the place it says that the point $\ell$ has excess $p$-adic degree.

### 2.2 The dictionary

Let $k$ be a finite field of characteristic $p_0$ and $C/k$ a curve. The second column is the classical theory of the constant field extension $\bar k/k$ at a prime different from $p_0$. Entries marked `cited` are quoted from memory.

| | curve $C$ over $k$ | $\mathbb Q$ at $v=p$ | $\mathbb Q$ at $v=\infty$ |
|---|---|---|---|
| one-parameter group | $\operatorname{Gal}(\bar k/k)=\hat{\mathbb Z}$ | $\Gamma_p$, tower $\mathbb Q(\mu_{p^\infty})$ | $\Gamma_\infty=\mathbb R_{>0}$, no tower, characters $t\mapsto t^{-s}$ |
| degree of a point | residue degree | $\deg_p(\ell)$ (Lemma 2.1) | $\log\ell$ |
| module | Tate module of the Jacobian | Iwasawa module $X_\infty(K)$ | none known (Hilbert–Pólya space) |
| characteristic element | numerator of the zeta function (Weil, `cited`) | $p$-adic L-function (Mazur–Wiles and Wiles, `cited`) | completed $\zeta_K(s)$, as a formal determinant only |
| genus | $2g$ = rank | $\lambda$-invariant | $\log\lvert d_K\rvert$, the density of zeros |
| Hurwitz for covers | Riemann–Hurwitz; Deuring–Shafarevich for the $p_0$-rank (`cited`) | Kida's formula for $p$-extensions of CM fields with $\mu=0$ (`cited`, §2.3) | $\log\lvert d_L\rvert=[L:K]\log\lvert d_K\rvert+\log N\mathfrak d_{L/K}$ |
| holomorphy of Artin L-functions | polynomial, from $H^0=H^2=0$ (`cited`) | $p$-adic Artin conjecture, from the main conjecture (Greenberg, Wiles, `cited`, §2.4) | Row 04, open |
| divisibility in extensions | polynomial quotient | divisibility of characteristic ideals (`cited`) | Row 10, open |
| location of zeros | Riemann hypothesis (Weil, `cited`) | no analogue known; $\mu=0$ for abelian fields (Ferrero–Washington, `cited`) | Row 20 |
| height pairing | Bockstein of Frobenius on $H^2$ of the surface (Schneider, Milne, `cited`) | $p$-adic height as a Bockstein of the Iwasawa module (Schneider, Perrin-Riou, `cited`) | Néron–Tate height; derivative formulas known in special cases only |
| Hodge data | slopes of Frobenius at $p_0$ | $D_{\mathrm{cris}}$; slopes govern the growth of zeros of the $p$-adic L-function (`cited`) | Γ-factors; they govern the $T\log T$ term of the zero count |
| Hurwitz for a map to a fixed curve | true for separable maps only | no formulation found (§8, I-2) | abc, Vojta, Szpiro, BMY (§4) |

The last line is the point of the table. In every column the cover formula is available and the formula for a map to a fixed target is either restricted (function fields), unformulated ($p$) or open ($\infty$).

### 2.3 Kida's formula as the cover formula at $p$

**Kida's formula** (`cited`: Kida 1980, with other proofs by Iwasawa and Sinnott; statement from memory). Let $p$ be odd, $L/K$ a finite $p$-extension of CM fields and $\mu^-(K)=0$. Then $\mu^-(L)=0$ and
$$\lambda^-(L)-\delta=[L_\infty:K_\infty]\,(\lambda^-(K)-\delta)+\sum_{w}(e(w)-1),$$
where $\delta=1$ if $\zeta_p\in K$ and $0$ otherwise, $w$ runs over the primes of $L_\infty^{+}$ not above $p$ that split in $L_\infty$, and $e(w)$ is the ramification index of $w$ in $L_\infty^{+}/K_\infty^{+}$.

*Worked instance* (derived here from the statement above and Lemma 2.1). Let $\ell\equiv1\pmod p$, let $k_\ell$ be the subfield of degree $p$ of $\mathbb Q(\zeta_\ell)$, $K=\mathbb Q(\zeta_p)$ and $L=Kk_\ell$. The primes of $K_\infty^{+}$ above $\ell$ number $\tfrac12\deg_p(\ell)=\tfrac12(p-1)p^{\,v_p(\ell-1)-1}$, each splits in $K_\infty$ because $-1\notin\overline{\langle\ell\rangle}$, and each is totally ramified in $L_\infty^{+}$. Hence
$$\lambda^-(L)-1=p\,(\lambda^-(K)-1)+(p-1)\cdot\tfrac12\deg_p(\ell).$$
This has the shape $2g'-2=p(2g-2)+(p-1)\deg(\text{branch point})$ with $\lambda^-$ for $g$ and $\deg_p$ for the degree. For $p=3$, where $\lambda^-(K)=0$, this gives $\lambda^-(L)=2\cdot3^{\,v_3(\ell-1)-1}-2$, which is even as it must be (the two odd characters of $L$ other than $\omega$ are conjugate over $\mathbb Q_3$).

*Consistency check by a second route* (`sketch`). Let $\chi$ be a character of order $p$ and conductor $\ell$, and $\pi=1-\zeta_p$. Since $\chi\equiv1\pmod\pi$ on integers prime to $\ell$, the $p$-adic L-function of $\chi$ is congruent modulo $\pi$ to the $p$-adic zeta function with its Euler factor at $\ell$ removed (the congruence of measures used by Sinnott, `cited`). With $1+T=(1+p)^{s}$ and $\ell=(1+p)^{a}$, $v_p(a)=v_p(\ell-1)-1$, that factor is $1-\ell^{-1}\langle\ell\rangle^{1-s}=1-(1+T)^{-a}$, of $\lambda$-invariant $p^{\,v_p(\ell-1)-1}$ and $\mu=0$. For $p=3$ the $3$-adic zeta function is a unit divided by a linear factor, so the power series of $\chi$ has $\lambda=3^{\,v_3(\ell-1)-1}-1$, and the two conjugate characters give $\lambda^-(L)=2\cdot3^{\,v_3(\ell-1)-1}-2$, the same number. The first route counts ramified primes of the tower; the second counts zeros of an Euler factor. Their agreement is the identity $\deg_p(\ell)=$ number of zeros of the Euler factor at $\ell$, which is the $p$-adic form of "a point of degree $d$ contributes $d$ zeros".

*Check by exact computation* (`numeric`, `kida_check.py`, integer arithmetic only). Let $\rho$ have order $3^n$ and conductor $3^{n+1}$ and let $\zeta=\rho(1+3)^{\pm1}$. The interpolation property gives $L_3(0,\chi\rho)=-B_{1,\chi\rho\omega^{-1}}=f(\zeta-1)$ for the power series $f$ of $\chi$ (`cited`). The coefficients of $f$ lie in $\mathbb Z_3[\zeta_3]$ and $v_3(\zeta-1)=1/(2\cdot3^{n-1})$, so whenever the computed valuation of the Bernoulli number is $k/(2\cdot3^{n-1})$ with $k<3^{n-1}$, it follows that $\mu=0$ and $\lambda=k$. The norm of $B_{1,\chi\rho\omega^{-1}}$ from $\mathbb Q(\zeta_{3^n})$ was computed exactly, and its 3-adic valuation is $k$:

| $\ell$ | 7 | 13 | 31 | 43 | 19 | 37 | 73 | 109 |
|---|---|---|---|---|---|---|---|---|
| $v_3(\ell-1)$ | 1 | 1 | 1 | 1 | 2 | 2 | 2 | 3 |
| predicted $\lambda(\chi)=3^{\,v_3(\ell-1)-1}-1$ | 0 | 0 | 0 | 0 | 2 | 2 | 2 | 8 |
| computed $k$ | 0 | 0 | 0 | 0 | 2 | 2 | 2 | 8 |

($n=2$, except $n=3$ for $\ell=109$; $\ell=7$ and $\ell=19$ were repeated with $n=3$ with the same result; both cubic characters were run for each $\ell$.) So $\lambda^-(L)=2\lambda(\chi)$ agrees with the worked instance for these eight primes. The three values $0,2,8$ separate the prediction from any formula that ignores $v_3(\ell-1)$.

### 2.4 The shadows of Rows 04 and 10 at $p$

**$p$-adic Artin conjecture** (`cited`: Greenberg 1983 for the reduction to the main conjecture, Wiles 1990 for the main conjecture over totally real fields; from memory). Let $p$ be odd and $\rho$ an Artin representation of $G_{\mathbb Q}$ whose fixed field is totally real, with image of order prime to $p$ and without trivial constituent. Then the $p$-adic Artin L-function of $\rho$ is an Iwasawa function, that is, a bounded holomorphic function on the open unit disc given by a power series with integral coefficients. For images of order divisible by $p$ the statement is known up to a power of a uniformizer, as I recall it.

Two consequences for the anchors of the ledger, both `cited` and neither giving Gate credit:

- The even icosahedral representations of `ARTIN-A5-PAIR` have totally real fixed fields and image $A_5$ of order 60. For every prime $p\ge7$ their $p$-adic L-functions are holomorphic. The complex statement is open exactly because no automorphic form is known for even representations.
- For totally real $K\supset k$ the quotient of $p$-adic zeta functions $\zeta_{K,p}/\zeta_{k,p}$ is holomorphic for the same reason, which is the shadow of `DedekindConjecture.Quotient`.

The proof at $p$ has one mechanism: the L-function is the characteristic series of $\Gamma_p$ on a finitely generated torsion module, and holomorphy is the absence of a pseudo-null or pole-producing part. This is why the dream is stated for a module and not for a function. What the shadow cannot give is the location of zeros: there is no statement at $p$ that plays the part of Row 20.

## 3. Two Hurwitz inequalities over a function field

Let $k$ be an algebraically closed field of characteristic $p_0\ge0$, $C$ a smooth projective curve of genus $g$ over $k$ and $f\in k(C)$ non-constant. Let $S=f^{-1}\{0,1,\infty\}$ as a set and $r=\#S$.

**Proposition 3.1** (theorem; Mason–Stothers by two covers). Let $n\ge4$ be prime to $p_0$. Let $C_n$ be the smooth projective curve with function field $k(C)(f^{1/n},(1-f)^{1/n})$, $m=[k(C_n):k(C)]$, and $F_n$ the Fermat curve $U^n+V^n=1$.

1. (cover side) $2g(C_n)-2\le m\,(2g-2)+m\,r\,(1-\tfrac1n)$.
2. (target side) If $f$ is separable, then $2g(C_n)-2\ge\dfrac{m\deg f}{n^2}\cdot n(n-3)$.

Consequently $\deg f\cdot(1-\tfrac3n)\le 2g-2+r(1-\tfrac1n)$ for separable $f$, and letting $n\to\infty$ gives $\deg f\le 2g-2+r$.

*Proof.* (1) $C_n\to C$ is a Kummer cover with group a subgroup of $\mu_n^2$ of order $m$. It is tamely ramified since $p_0\nmid n$, and it is unramified outside $S$ because $f$ and $1-f$ are units there and units are $n$-th powers in the complete local ring. Each ramification index divides $n$. Riemann–Hurwitz gives $2g(C_n)-2=m(2g-2)+\sum_{P\in S}\frac{m}{e_P}(e_P-1)$ and $\frac{e_P-1}{e_P}\le1-\frac1n$.

(2) The pair $(U,V)=(f^{1/n},(1-f)^{1/n})$ is a morphism $\varphi:C_n\to F_n$. With $\pi:F_n\to\mathbb P^1$, $\pi=U^n$, of degree $n^2$ and $\psi:C_n\to C$ of degree $m$ one has $\pi\circ\varphi=f\circ\psi$, so $\deg\varphi=m\deg f/n^2$. Since $\psi$ and $f$ are separable, so is $\pi\circ\varphi$, hence $\varphi$. Riemann–Hurwitz for $\varphi$ gives $2g(C_n)-2\ge\deg\varphi\,(2g(F_n)-2)$, and $2g(F_n)-2=n(n-3)$. $\square$

**Remark 3.2** (what each side uses). Part 1 is a statement about a tame Galois cover and its branch locus. It can be read off from Euler characteristics in any cohomology theory with a Grothendieck–Ogg–Shafarevich formula; it never sees $\deg f$. Part 2 compares the canonical degree of $C_n$ with the pull-back of the canonical degree of a fixed curve. It is false without separability: if $p_0>0$ and $f=u^{p_0}$, then $\deg f$ is multiplied by $p_0$ while $C$, $S$ and $g(C_n)$ stay bounded as in part 1. The relative Frobenius is a universal homeomorphism and induces isomorphisms on étale cohomology with all correspondences, so no argument that uses only such a module with its Frobenius can prove part 2. This is the function-field form of the earlier finding in the register (`CLM-W21-E5R1-006`) that Walls 1 and 3 need a Hodge filtration or a derivation; Proposition 3.1 locates the need in one inequality.

**Remark 3.3** (the $p_0$-rank). Over a field of characteristic $p_0$ the cover formula for $p_0$-covers has two forms: Riemann–Hurwitz for the genus, with wild conductor terms, and Deuring–Shafarevich for the $p_0$-rank, with $e-1$ only. For an Artin–Schreier cover $y^{p_0}-y=u$ with poles of orders $m_Q$ prime to $p_0$ the ramification term of $2g-2$ is $(p_0-1)\sum_Q(m_Q+1)\deg Q$ and that of $2(\gamma-1)$ is $2(p_0-1)\sum_Q\deg Q$. Their difference is $(p_0-1)\sum_Q(m_Q-1)\deg Q$, the excess of the pole divisor of $u$ over its support. So a height enters the genus of a cover through wild conductors and is invisible to the $p_0$-rank. Kida's formula is the analogue of Deuring–Shafarevich. See §8, I-3.

## 4. The two sides over the rationals

Let $r$ be an odd prime, $x=a/c$ as in §0, and
$$K_r(x)=\mathbb Q\bigl(\zeta_r,\ x^{1/r},\ (1-x)^{1/r}\bigr),$$
the splitting field of $(T^r-x)(T^r-(1-x))$. It is Galois over $\mathbb Q$ of degree dividing $(r-1)r^2$. It is unchanged under $x\mapsto1-x$ and $x\mapsto1/x$ (because $-1$ is an $r$-th power), hence under the six permutations of $(a,b,-c)$. Put
$$\operatorname{rad}^{\flat}_r(abc)=\prod_{\ell\ne r,\ r\nmid v_\ell(abc)}\ell .$$

**Proposition 4.1** (theorem; cover side). $\log\operatorname{rd}(K_r(x))=(1-\tfrac1r)\log\operatorname{rad}^{\flat}_r(abc)+W$ with $0\le W<3\log r$.

*Proof.* Let $\ell\ne r$. Exactly one of $a,b,c$ can be divisible by $\ell$; let $v$ be its valuation ($v=0$ if none). Over the maximal unramified extension $\mathbb Q_\ell^{\mathrm{ur}}$, which contains $\zeta_r$ and in which every unit is an $r$-th power, $K_r(x)\mathbb Q_\ell^{\mathrm{ur}}=\mathbb Q_\ell^{\mathrm{ur}}(\ell^{v_1/r},\ell^{v_2/r})$ with $(v_1,v_2)=(v_\ell(x),v_\ell(1-x))\in\{(v,0),(0,v),(-v,-v)\}$. This is $\mathbb Q_\ell^{\mathrm{ur}}(\ell^{1/r})$ if $r\nmid v$ and trivial otherwise. So the ramification index at $\ell$ is $e_\ell=r$ or $1$, and it is tame. For a Galois extension with tame index $e_\ell$ the exponent of $\ell$ in the discriminant is $[K:\mathbb Q]\cdot(1-1/e_\ell)$. This gives the first term. $W$ is the contribution of $r$. For any prime $\mathfrak P$ of ramification index $e$ over $r$ the different exponent is at most $e-1+e\,v_r(e)$ (`cited`: Serre, *Local Fields*, Ch. III), so the exponent of $r$ in $d_K$ is less than $[K:\mathbb Q]\cdot(1+v_r(e))$, and $v_r(e)\le2$ because $e$ divides $(r-1)r^2$. $\square$

Check (`numeric`, `p41_check.gp`, PARI 2.17): for $r=3$ and the twelve triples $1+2=3$, $1+8=9$, $5+27=32$, $3+125=128$, $1+80=81$, $32+49=81$, $7+20=27$, $2+5=7$, $1+27=28$, $27+8=35$, $8+27=35$, $1+1=2$ the discriminant of $K_3(x)$ was computed from a defining polynomial of the compositum, with maximality certified at the primes dividing $3abc$. In all twelve the exponent of each $\ell\ne3$ is $\frac23[K:\mathbb Q]$ or 0 as stated, and $W\in\{0.549,\,1.282,\,2.014,\,2.258\}$, below $3\log3=3.296$. The part of the polynomial discriminant prime to $3abc$ is a square in every case, as it must be if no other prime ramifies; that is a necessary condition only. The degree is 18 in eight cases and 6 in four ($1+8=9$, $1+27=28$, $8+27=35$, $1+1=2$).

**Proposition 4.2** (theorem; abc is the target side). Let $r$ be an odd prime.

(a) Suppose $\varepsilon>0$ and $C\ge0$ are such that $h(x)\le(1+\varepsilon)\log\operatorname{rad}(abc)+C$ for all $x$. Then for all $x$
$$\log\operatorname{rd}(K_r(x))\ \ge\ \bigl(1-\tfrac1r\bigr)\Bigl(\tfrac1{1+\varepsilon}-\tfrac3r\Bigr)h(x)-(C+\log r+1).$$

(b) Suppose $\kappa>0$ and $C'\ge0$ are such that $\log\operatorname{rd}(K_r(x))\ge\kappa\,h(x)-C'$ for all $x$. Then for all $x$
$$h(x)\ \le\ \frac{1-1/r}{\kappa}\,\log\operatorname{rad}(abc)+\frac{C'+3\log r}{\kappa}.$$

Hence the abc inequality with every $\varepsilon>0$ is equivalent to: for every $\eta>0$ there are $r_0$ and, for each prime $r\ge r_0$, a constant $C'_r$ with $\log\operatorname{rd}(K_r(x))\ge(1-\eta)h(x)-C'_r$ for all $x$.

*Proof.* (a) The primes $\ell$ with $r\mid v_\ell(abc)$, $v_\ell(abc)>0$, satisfy $\prod\ell^{\,r}\le|abc|\le 2e^{3h(x)}$, since $|b|\le2\max(|a|,|c|)$. So $\log\operatorname{rad}^{\flat}_r(abc)\ge\log\operatorname{rad}(abc)-\log r-\frac{3h(x)+\log2}{r}$. Insert the hypothesis in the form $\log\operatorname{rad}(abc)\ge\frac{h(x)-C}{1+\varepsilon}$ and apply Proposition 4.1 with $W\ge0$.

(b) By Proposition 4.1, $(1-\frac1r)\log\operatorname{rad}(abc)+3\log r\ge\log\operatorname{rd}(K_r(x))\ge\kappa h(x)-C'$.

For the last sentence, (a) gives the bound with $1-\eta=(1-\frac1r)(\frac1{1+\varepsilon}-\frac3r)$, which tends to $1$ as $\varepsilon\to0$, $r\to\infty$; and (b) with $\kappa=1-\eta$ gives abc with $1+\varepsilon=\frac{1-1/r}{1-\eta}$. $\square$

**Corollary 4.3** (implication from Row 02, exact). If `AbcInequalityRationals.Statement` holds, then for every $n\ge0$, every odd prime $r$ and every $x=a/c$ with $0<a<c$ coprime,
$$\log\operatorname{rd}(K_r(x))\ \ge\ \bigl(1-\tfrac1r\bigr)\Bigl(\tfrac{n+1}{n+2}-\tfrac3r\Bigr)\log c-\log T_3(12n+90)-\log r-1,$$
where $T_3(m)=2^{2^{2^m}}$. This is (a) with $\varepsilon=1/(n+1)$ and $C=\log T_3(12n+90)$; for $0<a<c$ one has $h(x)=\log c$ and the row gives $c\le T_3(12n+90)\operatorname{rad}(abc)^{1+\varepsilon}$.

**Remark 4.4** (the reading on Wall 2). When $[K_r(x):\mathbb Q(\zeta_r)]=r^2$, $\zeta_{K_r(x)}$ is the product of the $r^2$ Hecke L-functions $L(s,\chi_x^{\,i}\chi_{1-x}^{\,j})$ of $\mathbb Q(\zeta_r)$, where $\chi_y$ is the $r$-th power residue character of $y$. The number of zeros of $\zeta_K$ in the critical strip with $|\operatorname{Im}s|\le T$ is $\frac T\pi\log\bigl(|d_K|(T/2\pi e)^{[K:\mathbb Q]}\bigr)$ up to an error of order $\log(|d_K|T^{[K:\mathbb Q]})$ (`cited`). So Proposition 4.2 reads: abc holds if and only if, for large $r$, the Kummer L-functions of $x$ and $1-x$ have on average at least $\frac T\pi\,(r-1)\bigl((1-\eta)h(x)+\log\frac T{2\pi e}\bigr)$ zeros each up to height $T$. In the function-field column this lower bound is Proposition 3.1(2) and comes from one differential; no divisibility of zeta functions gives it, because $H^1(F_n)$ occurs in $H^1(C_n)$ once and not $\deg\varphi$ times.

**Remark 4.5** (the reading in Arakelov terms). The point $P_x=(x^{1/r},(1-x)^{1/r})$ of the Fermat curve has a horizontal divisor on a regular model. Its arithmetic discriminant in the sense of Vojta counts $v_\ell(abc)$ with multiplicity, the field discriminant counts each prime once, and the difference is the singularity of the horizontal divisor at the primes dividing $abc$, where the $r$ conjugates of $P_x$ meet with contact $v_\ell(abc)$. Adjunction gives only the bound by the arithmetic discriminant, which is trivial here. So abc is a bound for singularities of a horizontal curve, which is how it follows from an arithmetic Bogomolov–Miyaoka–Yau inequality (Row 05). I record this to mark that the cover side and adjunction are the same trivial half.

**Proposition 4.6** (theorem; the wild term is a Fermat quotient). Let $r$ be an odd prime and $y\in\mathbb Q_r^{\times}$, $y=r^{k}u$ with $u$ a unit. If $r\mid k$ and $u^{r-1}\equiv1\pmod{r^2}$, then $y$ is an $r$-th power in $\mathbb Q_r$. Otherwise $\mathbb Q_r(\zeta_r,y^{1/r})/\mathbb Q_r(\zeta_r)$ is totally ramified of degree $r$. Consequently the primes above $r$ are unramified in $K_r(x)/\mathbb Q(\zeta_r)$ if and only if $x$ and $1-x$ are $r$-th powers in $\mathbb Q_r$; they then split completely and $W=\frac{r-2}{r-1}\log r$, the least value of $W$. For $r\nmid abc$ the condition is $a^{r-1}\equiv b^{r-1}\equiv c^{r-1}\pmod{r^2}$.

*Proof.* Let $K=\mathbb Q_r(\zeta_r)$ with uniformizer $\pi=1-\zeta_r$, $v_\pi(r)=r-1$. If $r\nmid k$, then $v_\pi(y)=(r-1)k$ is prime to $r$ and $K(y^{1/r})/K$ is totally ramified. Let $r\mid k$, so that $y$ and $u$ differ by an $r$-th power, and write $u=\omega(u)(1+rt)$ with $\omega(u)\in\mu_{r-1}$, an $r$-th power, and $t\in\mathbb Z_r$. As in Lemma 2.1, $v_r(t)\ge1$ if and only if $u^{r-1}\equiv1\pmod{r^2}$. If $v_r(t)\ge1$, then $1+rt\in1+r^2\mathbb Z_r=(1+r\mathbb Z_r)^r$. If $t$ is a unit, $\beta=(1+rt)^{1/r}-1$ is a root of $X^r+\sum_{i=1}^{r-1}\binom riX^i-rt$. Its constant term has $v_\pi=r-1$ and the middle coefficients have $v_\pi\ge r-1$, so the Newton polygon is one segment of slope $-(r-1)/r$ and $v_\pi(\beta)=(r-1)/r$ has denominator $r$. For the global statement, $K_r(x)\mathbb Q_r=K(x^{1/r},(1-x)^{1/r})$, and each of the two Kummer extensions is trivial or totally ramified. In the unramified case the exponent of $r$ in $d_{K_r(x)}$ is $[K_r(x):\mathbb Q(\zeta_r)]\cdot(r-2)$, from $d_{\mathbb Q(\zeta_r)}=\pm r^{\,r-2}$. In the ramified case the relative different above $r$ is non-trivial and the exponent is larger. $\square$

In the check after Proposition 4.1 the value $W=0.549=\frac12\log3$ occurs for exactly the three triples $1+27=28$, $27+8=35$, $8+27=35$, and these are exactly the triples of the list for which $x$ and $1-x$ are cubes in $\mathbb Q_3$ (verified by hand from the criterion: for instance $28\equiv1$ and $35\equiv-1\pmod9$, while $5/32\equiv1\pmod 9$ is a cube but $27/32$ is not).

So the root discriminant of $K_r(x)$ has two parts. The tame part is the radical, the same for all $r$. The wild part at $r$ records whether $r$ is a common zero of the Fermat quotients of $x$ and $1-x$. §6 asks whether those zeros, as $r$ varies, are the divisor of a differential.

## 5. No finite genus, and where the height sits

### 5.1 The error term is unbounded

Over a function field the two inequalities of §3 combine to $\deg f\le 2g-2+r$ with no error term. Over $\mathbb Q$ no constant can take the place of $2g-2$.

**Proposition 5.1** (theorem, elementary). For $k\ge1$ let $a=1$, $b=3^{2^k}-1$, $c=3^{2^k}$ and $h=\log c=2^k\log3$. Then $v_2(b)=k+2$ and
$$h-\log\operatorname{rad}(abc)\ >\ (k+1)\log2-\log3\ >\ \log h-\tfrac12 .$$

*Proof.* $3^{2^k}-1=(3-1)(3+1)\prod_{j=1}^{k-1}(3^{2^j}+1)$ and $3^{2^j}+1\equiv2\pmod 4$ for $j\ge1$, so $v_2(b)=1+2+(k-1)=k+2$. Hence $\operatorname{rad}(b)\le 2\cdot b/2^{k+2}$ and $\operatorname{rad}(abc)=3\operatorname{rad}(b)<3c/2^{k+1}$, which is the first inequality. For the second, $(k+1)\log2-\log3=\log h+\log2-\log3-\log\log3$ and $\log2-\log3-\log\log3=-0.4995\ldots$ $\square$

Check (`numeric`, `p51_check.py`): for $k=1,\dots,6$ the radical was computed by factoring $b$; the three quantities are $0.4055>0.2877>0.2872$ at $k=1$ and $3.7534>3.7534>3.7529$ at $k=6$ (the first inequality is strict by less than $10^{-4}$ there), and $v_2(b)=k+2$ in all six cases. A control family $a=1$, $c=3^{2^k}+2$ gives $h-\log\operatorname{rad}=-2.30,-4.41,-8.79,-14.63$ for $k=1,\dots,4$, so the script does not report an excess for arbitrary triples.

**Corollary 5.2** (theorem). For every odd prime $r$ and every constant $C$ there is $x$ with $\log\operatorname{rd}(K_r(x))<(1-\tfrac1r)h(x)-C$.

*Proof.* By Proposition 4.1 and Proposition 5.1, $\log\operatorname{rd}(K_r(x))\le(1-\frac1r)(h-\log h+\frac12)+3\log r$ on the family. $\square$

So the lower bound of Proposition 4.2 cannot hold with $\eta=0$ at the natural slope $1-\frac1r$: for fixed $r$ the Kummer L-functions of $x$ and $1-x$ have fewer zeros than a function-field count would give, by an unbounded amount. The true size of the deficit is larger. Stewart and Tijdeman (`cited`, 1986, from memory) give infinitely many triples with $h-\log\operatorname{rad}(abc)\ge(4-\delta)\sqrt{h}/\log h$, and the refined conjecture of Robert, Stewart and Tenenbaum (`cited`, from memory) puts the truth at the order $\sqrt{h/\log h}$. A deficit of square-root size is not the genus of anything. It has the size of a fluctuation, which is the form in which §8, I-6 records it.

### 5.2 Height as a Hodge number: Szpiro over a complex function field

The table of §2.2 has the conductor in the row "genus". The height of an object is absent from the module column. Over a complex function field one can say exactly where it is.

**Proposition 5.3** (theorem; the argument is classical and is reproduced here because of what it identifies). Let $C$ be a smooth projective complex curve of genus $g$ and $\pi:X\to C$ a relatively minimal elliptic surface with a section and at least one singular fibre. Let $\Delta$ be its discriminant divisor and $N$ its conductor divisor (a multiplicative fibre counts 1, an additive fibre 2). Then
$$\deg\Delta\ \le\ 6\,(2g-2+\deg N),$$
and the inequality is the statement $2h^{2,0}(X)\le b_2(X)-\operatorname{rank}T$, where $T$ is the lattice spanned by the zero section and the fibre components.

*Proof.* Write $\chi=\chi(\mathcal O_X)$, $e_v$ for the Euler number of the fibre over $v$ and $m_v$ for its number of components. The following are standard (`cited`: Kodaira; Shioda): $\deg\Delta=\sum_ve_v=c_2(X)=12\chi$; $\chi>0$ and $q(X)=g$ since there is a singular fibre; the zero section, a fibre and the components of fibres that miss the zero section are linearly independent in $H^2(X,\mathbb Q)$, so $\operatorname{rank}T=2+\sum_v(m_v-1)$. From Kodaira's table $e_v=m_v$ for multiplicative fibres and $e_v=m_v+1$ for additive fibres, so $\sum_v\bigl(e_v-(m_v-1)\bigr)=\deg N$. Now $p_g=\chi-1+g$, $b_1=2g$ and $b_2=c_2-2+2b_1=12\chi-2+4g$. The classes in $T$ are algebraic, hence of type $(1,1)$, and $b_2=2p_g+h^{1,1}$ by Hodge symmetry. Therefore
$$2(\chi-1+g)=2p_g\le b_2-\operatorname{rank}T=12\chi-4+4g-\sum_v(m_v-1)=4g-4+\deg N,$$
which is $2\chi\le2g-2+\deg N$. Multiply by 6. $\square$

**Reading.** Let $W$ be the orthogonal complement of $T$ in $H^2(X,\mathbb Q)$. It is the cohomology $H^1(C,j_*R^1\pi_*\mathbb Q)$ of the curve $E/\mathbb C(C)$, the module whose characteristic polynomial is the L-function when the same construction is made over a finite field. The proof shows
$$\dim W=4g-4+\deg N,\qquad h^{2,0}(W)=\chi-1+g,$$
so the conductor is the rank of the module and the height $\chi=\frac1{12}\deg\Delta$ is its outer Hodge number, up to the genus of the base. Szpiro's inequality with its sharp constant 6 is $h^{2,0}(W)+h^{0,2}(W)\le\dim W$. It uses no derivative of the $j$-map. It uses that the module has a Hodge decomposition which is symmetric.

This is the positive form of the register's kill of `CLM-W21-E5R1-006`: a module with a group action sees $\dim W$; the height is a Hodge number of the same module.

**Remark 5.4** (characteristic $p_0$). Over $\bar{\mathbb F}_{p_0}(C)$ the inequality fails for Frobenius pull-backs: $\deg\Delta$ is multiplied by $p_0$, the conductor and the L-function are unchanged. In the proof, $c_2=12\chi$ and $\operatorname{rank}T\le b_2$ remain true, and the step that is lost is $b_2=2p_g+h^{1,1}$ with $T$ inside the $(1,1)$ part. The Frobenius pull-back has the same $W$ as a Galois module and a different $\chi$. So in characteristic $p_0$ the height is not determined by the $\ell$-adic module at all, in agreement with Remark 3.2.

### 5.3 The same place in the leading term

**Artin–Tate formula** (`cited`: Tate 1966, Milne 1975; from memory). For a smooth projective surface $X$ over $\mathbb F_q$ with finite Brauer group,
$$P_2(X,q^{-s})\ \sim\ \frac{|\operatorname{Br}(X)|\cdot|\operatorname{disc}\operatorname{NS}(X)|}{q^{\alpha(X)}\,|\operatorname{NS}(X)_{\rm tors}|^2}\,(1-q^{1-s})^{\rho(X)}\quad(s\to1),\qquad \alpha(X)=\chi(X,\mathcal O_X)-1+\dim\operatorname{PicVar}(X).$$
For an elliptic surface $\operatorname{Br}(X)$ is the Tate–Shafarevich group, the discriminant is the regulator up to fibre terms, and $\alpha(X)$ is the height $\chi$ up to the genus of the base. After division by $(1-q^{1-s})^{\rho(X)}$ the left side at $s=1$ is a product of $b_2-\rho$ factors $1-\alpha_i/q$ with $|\alpha_i|=q$, each of absolute value at most 2, so
$$\log_q\bigl(|\operatorname{Br}(X)|\cdot|\operatorname{disc}\operatorname{NS}(X)|\bigr)\ \le\ \alpha(X)+O\bigl(b_2/\log q\bigr)+2\log_q|\operatorname{NS}(X)_{\rm tors}| .$$
This is the upper half of a Brauer–Siegel statement: the product of the Tate–Shafarevich group and the regulator is bounded by the exponential of the height. The $p_0$-adic valuation of the left side of the formula is governed by the slopes of Frobenius below 1, so the same formula compares the Hodge number $\chi$ with the Newton polygon, and the $p_0$-part of $|\operatorname{Br}|\cdot\operatorname{disc}$ measures the gap (`cited`: Milne; from memory, not re-derived).

Over $\mathbb Q$ the conjecture of Birch and Swinnerton-Dyer puts $1/\Omega_E$ where $q^{\alpha}$ stands, and $1/\Omega_E$ is $e^{h_{\rm Fal}(E)}$ up to a factor bounded above and below by powers of $2+|h_{\rm Fal}(E)|$. Goldfeld and Szpiro (`cited`, 1995, from memory) showed that, granting that conjecture and standard bounds for the leading coefficient, Szpiro's inequality is equivalent to $|\text{Ш}(E)|\ll N_E^{1/2+\varepsilon}$.

**Conclusion of §5** (`heuristic`). In the package at a place, three numbers are attached to an object $M$ and they are of different kinds.

| number | in the module | rows that bound it |
|---|---|---|
| conductor, discriminant | rank of $X_v(M)$ (genus) | used as the input size throughout |
| height of a point of $M$ | Bockstein pairing at the fixed point | 25, 35 and, through point counts, 11–14, 26, 30, 36–38 |
| height of $M$ itself | outer Hodge number of $X_v(M)$; a volume in the leading term | 24, 33, 34, 05, 17, 29; and 01–03, 39 once the point $x$ is replaced by the fibre $K_r(x)$ of a cover (§4) |

The rows of the third kind assert that the outer Hodge number is at most a fixed fraction of the rank. Over $\mathbb C(C)$ that is Hodge symmetry (Proposition 5.3). The dream of §1 therefore needs a fourth entry: a Hodge decomposition of $X_\infty(M)$, that is, a division of the zeros of $L(M,s)$ into types whose regularized counts are the Hodge numbers. Nothing in this manuscript constructs it. §8, I-4 states what it would have to satisfy, and I-11 gives the form in which the height of an elliptic curve is already known to be read from L-functions.

## 6. Fermat quotients as a differential: a test and its outcome

The target-side inequality of §3 comes from one differential, $df/f$. Its zeros are at most $2g-2+r$ in number. Each prime $p$ of $\mathbb Z$ carries a substitute for a derivative, the Fermat quotient $\delta_p(n)=(n-n^p)/p$. This section asks whether the family $(\delta_p)_p$ behaves like the reductions of one differential. In $\mathbb F_q[t]$ it does, exactly. Over $\mathbb Z$ the test below says it does not.

### 6.1 The function-field law

Let $k=\mathbb F_q$ have characteristic $p_0$, let $P\in k[t]$ be monic irreducible and $|P|=q^{\deg P}$. For $f\in k[t]$ put
$$\delta_P(f)=\frac{f-f^{|P|}}{P}\bmod P\ \in k[t]/P .$$
For $P\nmid f$ call $P$ a *Wieferich place* of $f$ if $f^{|P|-1}\equiv1\pmod{P^2}$, that is, if $\delta_P(f)=0$.

**Theorem 6.1** (theorem). (a) $\delta_P(f)\equiv f'/P'\pmod P$ for every $f\in k[t]$, where $P'$ is invertible modulo $P$. In particular, for $P\nmid f$, $P$ is a Wieferich place of $f$ if and only if $P\mid f'$.

(b) Let $f$ be non-constant with $f'\ne0$, let $\operatorname{rad}^{\flat}(f)$ be the product of the irreducible $P\mid f$ with $p_0\nmid v_P(f)$, and count a Wieferich place $P$ with multiplicity $v_P(f')$. Then
$$\sum_{P\nmid f}v_P(f')\deg P+\sum_{P\mid f,\ p_0\mid v_P(f)}\bigl(v_P(f')-v_P(f)\bigr)\deg P\ =\ \deg\operatorname{rad}^{\flat}(f)+\deg f'-\deg f .$$
If $f$ is squarefree and $p_0\nmid\deg f$, the Wieferich places of $f$, with multiplicity, have total degree $\deg\operatorname{rad}(f)-1$.

*Proof.* (a) The ring $A=k[t]/P^2$ is local with residue field $\kappa=k[t]/P$ of order $|P|$. For $u\in A$ the element $\tau(u)=u^{|P|}$ depends only on $u\bmod P$, because $(u+Pw)^{|P|}=u^{|P|}+P^{|P|}w^{|P|}$ and $|P|\ge2$. So $f=\tau(f)+u_1P$ in $A$ with $u_1\bmod P=\delta_P(f)$. The derivation $d/dt$ maps $P^2k[t]$ into $Pk[t]$, so it induces an additive map $A\to\kappa$. It kills $\tau(f)$, which is a $p_0$-th power. Hence $f'\equiv u_1'P+u_1P'\equiv u_1P'\pmod P$. $P$ is separable because $k$ is perfect, so $P'$ is a unit modulo $P$.

(b) $\deg f'=\sum_Pv_P(f')\deg P$. If $P\mid f$ with $e=v_P(f)$ prime to $p_0$, then $v_P(f')=e-1$. Split the sum into $P\nmid f$, $P\mid f$ with $p_0\nmid e$, and $P\mid f$ with $p_0\mid e$, and subtract $\deg f=\sum_Pv_P(f)\deg P$. For the last sentence, $\deg f'=\deg f-1$ when $p_0\nmid\deg f$. $\square$

In words: all the local derivations $\delta_P$ are reductions of the single global derivation $d/dt$, rescaled by the units $P'$. The Wieferich places of $f$ are the zeros of the differential $df/f$ away from its poles, and the count $\deg\operatorname{rad}(f)-1$ is $2g-2$ plus the number of poles, with $g=0$.

Check (`numeric`, `t1_ffctrl.py`, brute-force modular powers, no use of the theorem): $p_0=3$, $\deg f\le7$, 276 polynomials against all 508 monic irreducibles of degree at most 7: no failure of the criterion in (a), none of the identity in (b), and all 135 cases with $3\nmid\deg f$ have multiplicity mass $\deg\operatorname{rad}^{\flat}(f)-1$. $p_0=5$, $\deg f\le5$, 200 polynomials, 829 irreducibles: no failures, all 180 cases agree. Polynomials that are $p_0$-th powers were skipped (24 for $p_0=3$).

### 6.2 The two readings over the integers

For $n\ge2$ and a bound $X$ let
$$W_X(n)=\sum_{p\le X,\ p\nmid n,\ n^{p-1}\equiv1\ (p^2)}\log p ,$$
the Wieferich mass of $n$ up to $X$. Two readings were written into the script header before the first run.

- (FF) *One differential.* The primes $p$ with $\delta_p(n)\equiv0$ are the zeros of a differential with simple poles along $\operatorname{rad}(n)$ and finite genus. Then $W_X(n)$ stabilizes as $X$ grows and $W_\infty(n)=\log\operatorname{rad}(n)+O(1)$. A regression of $W_X(n)$ on $\log\operatorname{rad}(n)$ has slope $+1$.
- (RM) *Independent places.* For each $p$ the class $\delta_p(n)\bmod p$ is uniform and the classes are independent in $p$. Then $W_X(n)$ has mean $\sum_{p\le X,\,p\nmid n}\frac{\log p}{p}=\log X+O(1)$, it does not stabilize, and the slope on $\log\operatorname{rad}(n)$ is near 0. In the range computed its (RM) value is $+0.054$, because $n$ with small radical are divisible by small primes and lose those terms of the sum.

What is provable is only the average: among the residues modulo $p^2$ prime to $p$, exactly $p-1$ satisfy $n^{p-1}\equiv1$, so for fixed $X$ the mean of $W_X(n)$ over $n\le N$ tends to $\sum_{p\le X}\frac{p-1}{p^2}\log p$ as $N\to\infty$ (`theorem`, by the Chinese remainder theorem). For a single $n$ nothing is known unconditionally, not even that infinitely many primes are not Wieferich for $n$; Silverman derived that from abc (`cited`, 1988, from memory).

### 6.3 Result

`numeric`, `t1_fast.py` with $2\le n\le5000$ and all 148,933 primes $p\le X=2\cdot10^6$. The script uses $\delta_p(mn)\equiv\delta_p(m)+\delta_p(n)$ on $p$-adic units, so one modular power per pair (prime $\ell\le5000$, $p$) suffices; a sample of pairs $(n,p)$ was compared with the direct definition, with no mismatch, and a direct implementation (`t1_wieferich.py`) agrees on a smaller range to all printed digits.

| quantity | observed | (RM) | (FF) |
|---|---|---|---|
| number of pairs $(n,p)$ with $\delta_p(n)\equiv0$ | 12,438 | 12,418.2 | bounded in $X$ |
| mean of $W_X(n)$ | 12.742 | 12.685 | mean of $\log\operatorname{rad}(n)+O(1)$, where the mean of $\log\operatorname{rad}$ is 6.788 |
| variance of $W_X(n)$ | 98.04 | 101.97 | — |
| slope of $W_X(n)$ on $\log\operatorname{rad}(n)$ | $-0.016\pm0.091$ | $+0.054$ | $+1$ |
| the same after subtracting the (RM) mean for each $n$ | $-0.071\pm0.091$ | 0 | — |
| share of $n$ with $W_X(n)=0$ | 0.071 | — | 0 for large $\operatorname{rad}(n)$ |
| share of $n$ with $\lvert W_X(n)-\log\operatorname{rad}(n)\rvert\le1$ | 0.078 | — | near 1 |

A control with the hits replaced by independent pseudo-random events of probability $1/p$ gives mean 13.16, variance 101.4 and slope $-0.008\pm0.093$. Subsamples: squarefree $n$ (3,041 values) slope $0.18\pm0.18$; prime $n$ slope $0.57\pm0.34$, which is 1.7 standard errors from 0 and 1.3 from 1 and decides nothing by itself. The known small Wieferich pairs are reproduced (base 2: 1093, 3511; base 3: 11, 1006003; base 5: 2, 20771, 40487; base 7: 5, 491531; base 10: 3, 487).

Stabilization was tested separately (`numeric`, `t1_ranges.py`, direct modular powers): for the 669 prime bases $\ell\le5000$, the pairs $(\ell,p)$ with $\delta_p(\ell)\equiv0$ by range of $p$.

| range of $p$ | pairs | (RM) expectation | mass per base | (RM) |
|---|---|---|---|---|
| $[10,10^2)$ | 409 | 418.6 | 2.00 | 2.05 |
| $[10^2,10^3)$ | 257 | 264.0 | 2.18 | 2.24 |
| $[10^3,10^4)$ | 222 | 190.4 | 2.68 | 2.28 |
| $[10^4,10^5)$ | 150 | 148.7 | 2.31 | 2.29 |
| $[10^5,10^6)$ | 120 | 121.8 | 2.25 | 2.30 |
| $[10^6,2\cdot10^6]$ | 35 | 32.8 | 0.74 | 0.69 |

Each decade of $p$ adds about $\log10=2.30$ to the mass, as (RM) requires and (FF) forbids. The range $[10^3,10^4)$ is 2.3 standard deviations above expectation; with six ranges this is unremarkable, and it is recorded so that a later run can look at it.

**Outcome.** (FF) is rejected at eleven standard errors on the slope, and independently by the absence of stabilization: the mass grows by a constant per decade of $p$ up to $2\cdot10^6$. (RM) is not rejected by any of the statistics computed. The test had the power to see (FF): the function-field control of §6.1, run through the same definitions, returns the law exactly.

**What this says about the dream.** The local derivations $\delta_p$ exist at every place, in agreement with the principle of one package per place, and each is visible in the package as the wild term of the Fermat fibre field at $r=p$ (Proposition 4.6). They do not assemble: the zero set of $\delta_\bullet(n)$ looks like an independent random set of primes of density $1/p$ with infinite mass, with no trace of $\operatorname{rad}(n)$. In $\mathbb F_q[t]$ the assembling is done by $d/dt$, a derivation over the constant field. This is the same missing object as in §3 (the differential of the target side) and §5 (the Hodge number), seen from a third side, and the test removes the cheapest candidate for it. It does not touch the possibility that a differential exists whose zeros are not the Wieferich primes.

## 7. The 41 statements against the package

This section is a classification, tagged `heuristic` as a whole. It proves nothing about any row. Rows marked † were classified from the file name and the ledger line only, rows marked ‡ from the list of definitions in the file; the others were read in full. Row numbers are those of `STRENGTH_LEDGER.md`.

| group | rows | what the rows assert, in terms of the package at $\infty$ | entry of the package they need | status at a finite place $p$ | status over a function field |
|---|---|---|---|---|---|
| A. characteristic element | 20, 04, 10 | zeros on the line (20); no pole part for an Artin representation (04); divisibility in extensions (10) | the module $X_\infty$ (04, 10); a positive form on it (20) | 04, 10: theorems for totally real fields (§2.4). 20: no analogue | theorems (`cited`) |
| B. size of the module | 09 | number of fields of given degree and bounded discriminant; torsion of class groups against the discriminant | number of generators of $X_\infty(K)$ against the genus | $\mu=0$ for abelian fields; Kida's formula (§2.3) | $\ell$-torsion of a Jacobian is at most $\ell^{2g}$: finite rank gives exponent $\log\ell/\log q$, not $\varepsilon$ |
| C. target side | 01, 02, 03, 39‡, 05‡, 33‡, 34‡, 24‡, 17, 29† | height of an object is at most a constant times its logarithmic conductor or discriminant | a Hodge decomposition of $X_\infty$ (§5) or a differential (§3) | no formulation found (§8, I-2) | theorems for separable or non-isotrivial data; false without that hypothesis |
| C′. target side at chosen places | 15, 16, 18, 21 | proximity to a divisor at finitely many places is at most the height times $1+\varepsilon$ | as C, truncated to a finite set of places | Skolem–Mahler–Lech and Chabauty use one place and give finiteness without height | theorems with Frobenius exceptions (`cited`) |
| D. points on objects of bounded genus | 13†, 14†, 26, 30†, 11†, 12†, 06†, 07†, 08†, 36, 37, 38 | points of a variety of general type have bounded height (26) or bounded number (36, 37, 38); for the † rows the split between the two was not read off the files | C applied to a cover of the variety, then counting | number bounds from one place in special cases; no height | theorems with isotriviality exceptions (`cited`) |
| E. Bockstein side | 25‡, 35, 28, 40†, 41† | the canonical height of a non-torsion point is at least a constant times the height of the object (25); torsion and Galois image depend on the degree only (35, 28); unlikely intersections (40, 41) | a lower bound for the Bockstein pairing by the outer Hodge number | $p$-adic heights exist and are not positive, so no lower bound has a meaning | 25 is a theorem of Hindry and Silverman (`cited`, from memory) |
| F. elementary statements resting on C′ or D | 19, 22†, 23, 27, 31†, 32 | sum–product growth, polynomial pairings, values of polynomials, zeros and signs of recurrences | none of their own; they inherit from C′ and D as the ledger records | 32: Skolem–Mahler–Lech is a proof at one place | not examined |

Three observations come out of the table.

**7.1 Group A needs less than the others.** Rows 04 and 10 are statements about the module alone and their shadows at $p$ are theorems. This agrees with the register's finding that a module with a group action keeps Wall 2. Row 20 is recorded in the ledger as kernel-compiled through trusted imports; this manuscript neither uses nor assesses that.

**7.2 Count rows and height rows separate.** Every proof at a single finite place that I know (Strassmann's bound in Skolem–Mahler–Lech, Chabauty–Coleman, their non-abelian extensions) bounds the number of solutions by a Newton-polygon quantity and gives no bound for their height. Among the rows read in full, those that ask for a number only are 36, 37, 38 and the zero-set clauses of 32, and those that ask for a height or a threshold are 26, 15, 16, 18 and the bound clauses of 32. By their names, 13, 14, 30 and 07 belong to the second set; this was not checked against the files. The package at $p$ can be expected to reach the first set and not the second. This is a prediction about methods, and a single proof at one finite place of a height bound for one of the rows of the second set would refute it.

**7.3 Groups C, C′, D, E need one and the same missing entry.** All of them compare the outer Hodge number of the module with its rank or with its Bockstein pairing. Over a complex function field the comparison is Hodge symmetry. The count of rows is 3 in group A, 1 in B, 31 in C to E and 6 in F, so by this reading three quarters of the archive wait on a single object, and that object is absent at every place of $\mathbb Q$ taken alone.

## 8. Idea notes

Each note gives the statement or mechanism, what suggests it, what would confirm or kill it, and a status tag. None of them is proved.

**I-1. The entropy of $x$ is the carry of the Fermat quotient.** *Statement.* $\delta_p(a+b)-\delta_p(a)-\delta_p(b)=-\sum_{i=1}^{p-1}\frac1p\binom pi a^ib^{p-i}$, and for $x=a/c$ this is $c^p$ times a polynomial in $x$ that satisfies the four-term functional equation of the entropy $-x\log x-(1-x)\log(1-x)$ (Kontsevich's observation, `cited` from memory). The real entropy of $x$ is $\frac1c\log\frac{c^c}{a^ab^b}$, the logarithm of the constant of Belyi's function $t^a(1-t)^b$. *What suggested it.* An object that is defined at every place and is tied to the equation $a+b=c$ itself. *What was found.* Summed over all places with the natural normalization, the entropy of $x$ is the product formula for the rational number $c^c/(a^ab^b)$ and carries no inequality. *Kill.* Done by that computation. *Status:* `abandoned` as a route to an inequality; kept as the reason why $\delta_p$ is not additive.

**I-2. A formulation of abc at a finite place.** *Statement sought.* A function $F_p(a,b,c)$ built from $\Gamma_p$ and $\deg_p$ with an inequality that is true in $\mathbb F_q[t]$ at primes $\ell\ne p_0$ and non-trivial over $\mathbb Z$. *What was tried.* Height $\sum_\ell|v_\ell(x)|\deg_p(\ell)$ against radical $\sum_{\ell\mid abc}\deg_p(\ell)$. *Why it fails.* $\deg_p$ is an index and not a homomorphism, so principal divisors do not have $p$-adic degree zero and there is no product formula; and $\deg_p(\ell)$ is 1 for most $\ell$ and occasionally very large, so sums over the primes of $abc$ are dominated by single terms. *Confirm.* A formulation with a product formula and a proof in $\mathbb F_q[t]$. *Kill.* A proof that every functional of the divisor of $x$ on the $p$-adic tower that vanishes on principal divisors factors through the usual degree. *Status:* `abandoned` in the form tried; the question is open.

**I-3. A genus at $p$ beyond $\lambda$.** *Statement.* By Remark 3.3 a height enters the genus of a cover through wild conductors and is invisible to the $p_0$-rank. Kida's formula is the analogue of the $p_0$-rank formula, so $\lambda$ is the étale part of something larger. The conjecture is that there is an invariant $g_p(K)\ge\lambda(K)$ of a number field with a cover formula whose ramification terms are wild conductors at $p$, and that for $K_p(x)$ those terms are the Fermat quotients of Proposition 4.6. *What suggests it.* Deuring–Shafarevich against Riemann–Hurwitz; Proposition 4.6; the fact that $v_p(d_K)$ grows in the cyclotomic tower while $\lambda$ stays bounded. *Confirm.* A formula of Kida type for the $p$-part of the different in $p$-extensions that is exact and not only an inequality. *Kill.* Two $p$-extensions of CM fields with equal $\lambda^-$, equal tame data and different wild conductors at $p$ for which every invariant of the Iwasawa module agrees. *Status:* `conjecture`.

**I-4. Hodge types for zeros.** *Statement.* For an elliptic curve $E/\mathbb Q$ the zeros of $L(E,s)$ carry a division into three types with regularized counts $h^{2,0}=h^{0,2}=h_{\rm Fal}(E)+O(1)$ and $h^{1,1}=\log N_E-2h_{\rm Fal}(E)+O(1)$, the types $(2,0)$ and $(0,2)$ being exchanged by the functional equation. The height conjecture (Row 24) in the form $h_{\rm Fal}(E)\le(\frac12+\varepsilon)\log N_E+C_\varepsilon$ is then $h^{1,1}\ge-\varepsilon\log N_E-O_\varepsilon(1)$. *What suggests it.* Proposition 5.3 and its reading; the place of the height in the Artin–Tate formula. *A test it passes.* The zeros depend on $E$ only through its isogeny class. Over $\mathbb Q$ isogenies between elliptic curves have bounded degree (Mazur, Kenku, `cited`), so $h_{\rm Fal}$ is an invariant of the isogeny class up to $O(1)$, as the statement requires. The discriminant is not: the note has to be stated with the Faltings height, and it would be false with $\frac1{12}\log|\Delta_E|$. Over $\mathbb F_q(C)$ the same test fails because of Frobenius (Remark 5.4). Under a quadratic twist by $d$ prime to $N_E$ the conductor is multiplied by $d^2$ and the height grows by $\frac12\log|d|$, so $(h^{2,0},h^{1,1},h^{0,2})$ grows by $(\frac12,1,\frac12)\log|d|$, which is consistent. *Confirm.* A statistic of low-lying zeros, or of the explicit formula with a test function, that separates isogeny classes of equal conductor and different height. *Kill.* A proof that the one-level and two-level densities and the explicit formula depend on the conductor and the Γ-factor only, to all orders in which a term of size $h_{\rm Fal}/\log N$ could appear. *Status:* `heuristic`. I-11 gives the form in which the height is known to be read from L-functions.

**I-5. Tate–Shafarevich growth as the Hodge–Newton gap.** *Statement.* Over $\mathbb F_q(C)$ the Frobenius pull-backs $E^{(p_0^n)}$ have the same L-function and height multiplied by $p_0^n$, so by the Artin–Tate formula the product of the Tate–Shafarevich group and the regulator grows like $q^{p_0^n\chi}$. The whole growth of the height in an inseparable family is paid by that product. *What suggests it.* §5.3. *Confirm or kill.* This is a consequence of cited theorems and can be checked on a Legendre curve over $\mathbb F_3(t)$ by computing the regulator of a known point on the first two pull-backs. Not done. *Over $\mathbb Q$.* The corresponding statement is that within an isogeny class the full quotient of the Birch–Swinnerton-Dyer formula (order of the Tate–Shafarevich group, regulator, real period, Tamagawa numbers, torsion) is constant (Cassels, `cited`). *Status:* `sketch`.

**I-6. The error term of abc is a fluctuation.** *Statement.* $h(x)-\log\operatorname{rad}(abc)$ has no finite bound (Proposition 5.1) and its extreme size is conjecturally of order $\sqrt{h/\log h}$. The remainder $S(T)$ of the zero count has no finite bound and its extreme size is conjecturally of order $\sqrt{\log T\log\log T}$. In both cases the quantity is the difference between a count with multiplicity and a smooth main term. Through Remark 4.4 the first is a statement about the second for the Kummer L-functions, in the conductor aspect. *Confirm.* A derivation of the exponent $\frac12$ in the first from a random model for zeros in the conductor aspect. *Kill.* The known extremal families (Stewart–Tijdeman) come from the geometry of numbers and not from zeros; if their excess is forced by small prime factors alone, as in Proposition 5.1, the analogy is of size only. *Status:* `heuristic`.

**I-7. The Lefschetz factor of the adele class space.** *Statement.* In Connes' trace formula the contribution of a place $v$ has the factor $1/|1-u|_v$, the transversality of the fixed point of multiplication by $u$. For $u=x$ the product of $|1-x|_v$ over a set of places is the truncated counting function that abc bounds. So abc is a statement of uniform transversality for the action of $\mathbb Q^{\times}$, and the Weil positivity that would give Row 20 is a statement about the same factors. *What suggests it.* Both use $|1-u|_v$ and nothing else of $u$. *Confirm.* An inequality between the Weil functional on test functions supported near $x$ and the height of $x$. *Kill.* The trace formula sees $u$ only through its idele class, where $u\in\mathbb Q^{\times}$ is trivial; the factor $|1-u|_v$ enters through the fixed points and their product over all places is 1 by the product formula. So the global identity carries no information about a single $x$, as in I-1. *Status:* `abandoned` unless a truncation is found that survives the product formula.

**I-8. Globality as automorphy.** *Statement.* A compatible family of local points on a curve of genus at least 2 gives, through a family of motives over the curve, a compatible system of Galois representations fibre by fibre. If every such system that is locally of geometric origin is automorphic and automorphic systems come from global points, the finite-descent obstruction is the only one. *What suggests it.* The $p$-adic shadows of §2.4 are proved by the main conjecture, which is of this kind. *Status at a look.* This reduces to Stoll's conjecture on finite descent together with converse theorems, and gives counts, not heights (§7.2). *Kill.* Already limited by §7.2. *Status:* `abandoned` for Wall 1 heights; `heuristic` for counts.

**I-9. Zeros forced by a height.** *Statement.* For fixed large $r$ the Kummer L-functions of $x$ have at least $(1-\eta)h(x)\frac T\pi$ zeros each up to height $T$, on average over the $r^2$ characters (Remark 4.4; equivalent to abc). A weaker statement of the same kind: the geometric mean of the conductors of the characters $\chi_x^i\chi_{1-x}^j$ is at least $h(x)^{\kappa}$ for some $\kappa>0$. By Proposition 4.1 a bound $\log\operatorname{rd}(K_r(x))\ge\kappa\log h(x)-C'$ gives $h(x)\le C''\operatorname{rad}(abc)^{(1-1/r)/\kappa}$. *What is known.* $\log c\ll\operatorname{rad}(abc)^{1/3+\varepsilon}$ (Stewart–Yu, `cited`), from linear forms in logarithms. So the statement is new only for $\kappa>3(1-\frac1r)$. *Confirm.* A proof from the L-function side of any lower bound for the conductor of a Kummer character that grows with the height. *Kill.* None needed; it is a restatement. *Status:* `sketch`; recorded because it turns a Wall 1 bound into a statement about conductors of Hecke characters, where Wall 2 tools apply.

**I-10. Uniform point counts as class-group statements.** *Statement.* For the twisted Fermat curves $aU^r+bV^r=c$ the points over $\mathbb Q$ are bounded in number by Row 37, uniformly in $(a,b,c)$. Descent turns a point into an unramified-outside-$rabc$ Kummer class, so a uniform count is a bound for a part of the $r$-torsion of class groups of the fields $K_r(x)$ that does not grow with their discriminant. *What suggests it.* §4 and group B of §7. *Confirm.* An explicit map from points to classes with finite fibres of bounded size. *Kill.* If the classes produced are always trivial in the class group and live in units only, the link to Row 09 is empty. Not examined. *Status:* `sketch`.

**I-11. The height of an object is the size of its adjoint.** *Statement.* Three objects in this manuscript play the part of the missing entry: the differential of §3, the Hodge number of §5 and the derivation of §6. Over a function field they are one object. For a semistable elliptic fibration with bad locus $S$ it is the Kodaira–Spencer map $\omega^{\otimes2}\to\Omega^1_C(\log S)$ (`cited`). It is a class in the cohomology of the adjoint (symmetric square) of the module of $E$, its non-vanishing is non-isotriviality, and comparing degrees gives $2\deg\omega\le2g-2+\#S$, which is the inequality of Proposition 5.3 in the semistable case, where $\deg N=\#S$. Over $\mathbb Q$ the substitute that exists is the congruence module of the newform $f_E$: for the optimal curve, $h_{\rm Fal}(E)=\frac12\log\deg\varphi_E-\frac12\log\lVert f_E\rVert^2+O(1)$ up to the Manin constant, $\lVert f_E\rVert^2=N_E^{1+o(1)}$ is a value of the symmetric square L-function, and $\deg\varphi_E$ divides the congruence number of $f_E$ and agrees with it away from primes whose square divides $N_E$; the congruence number is in turn the order of a Selmer group of the adjoint, by the results around modularity lifting (`cited` from memory, hypotheses not re-checked: Frey; Mai–Murty; Hida; Ribet; Agashe–Ribet–Stein; Flach; Diamond–Flach–Guo). So the height conjecture is $\deg\varphi_E\le N_E^{2+\varepsilon}$, a bound for a Bockstein-type module of $\operatorname{Ad}(M)$. *Reading in the package.* The height of $M$ is not an invariant of $X_v(M)$. It is the size of $X_v(\operatorname{Ad}M)$ at the fixed point, measured against the periods of $M$. A Hodge number of $M$ over a function field becomes a Selmer order of $\operatorname{Ad}M$ over $\mathbb Q$. *What this would give.* The rows of group C for elliptic curves become bounds for adjoint Selmer groups, which are statements of the kind of group E and of Wall 3. *The naive transfer to §4 fails.* For the Kummer characters themselves the adjoint is the trivial representation, and the deformation ring of a character of $\mathbb Q(\zeta_r)$ unramified outside $S$ is the completed group ring of a ray class group. It depends on $r$ and $S$ only and not on $x$. So no Selmer group of the adjoint of $\chi_x$ or $\chi_{1-x}$ can have order $h(x)$; the kill criterion written for this note before the check is met in this form. *What survives.* For elliptic curves the height enters through the degree of the parametrization, and the congruence module measures the position of $\varphi^{*}H^1(E)$ in $H^1(X_0(N))$, where the two pairings differ by $\deg\varphi$. The Fermat analogue of the parametrization is the map $\varphi:C_n\to F_n$ of Proposition 3.1, of degree $m\deg f/n^2$, and over $\mathbb Q$ the point $P_x=(x^{1/r},(1-x)^{1/r})$ of the Fermat curve over $K_r(x)$. The height of $x$ is, up to a constant factor depending on $r$ and a term of lower order, the Néron–Tate height of $P_x$ on the Jacobian of the Fermat curve, a Bockstein quantity on a fixed abelian variety over a varying field. In this form Proposition 4.2 is the conjecture of Vojta for algebraic points on a curve with the discriminant term, restricted to the points $P_x$, and the formula of Birch and Swinnerton-Dyer over $K_r(x)$ bounds that height only by a power of the discriminant, which gives $h(x)\le\operatorname{rad}(abc)^{C(r)}$ and is weaker than the theorem of Stewart and Yu. *Confirm.* A lattice attached to $K_r(x)$ in which the class of $P_x$ generates a sublattice whose index is $h(x)$ up to bounded factors. *Kill.* None is known for this form. *Status:* `heuristic` for elliptic curves, built on cited equivalences; `abandoned` in the naive form for Kummer characters.

## 9. Where the proposal stands

**Against the North Star.** The proposal of §1 is not a theory that unifies the 41 statements. It is a dictionary in which three of them (group A) are statements about a module and have proved shadows at every finite place, and 31 of them (groups C to E) need one further entry that the manuscript identifies in three equivalent function-field forms and does not construct over $\mathbb Q$.

**Against `OBS-NS1-COMMON`.** The obstruction asks for one Tier-1 mechanism with non-vacuous new deductions on at least two walls and a preregistered falsifiable prediction on the third. That is not met. Corollary 4.3 is an exact implication from a Wall 1 row to a discriminant bound, and Remark 4.4 restates it on Wall 2; a restatement is not a deduction on Wall 2. The prediction of §7.2 is about methods and not about arithmetic. The numerical test of §6 was preregistered and falsifiable, and it came out against the candidate mechanism.

**What changed during the work.** The dream was first stated with the conductor as the only numerical invariant of the module. Proposition 3.1 and Remark 3.2 show that the height cannot be recovered from such a module over a function field of positive characteristic. Proposition 5.3 shows where it is in characteristic zero. The test of §6 removes the simplest arithmetic candidate for the derivation. Note I-11 is what remains: over $\mathbb Q$ the height of an elliptic curve is read from the adjoint. For the Fermat fibre fields of §4 the naive form of that reading fails (R6 in §10), and a form through the Fermat point $P_x$ is open.

**Custody.** Nothing in `statements_only/` or in any tracked file was edited; no build was run; no upstream code was executed; nothing was committed. One deviation is recorded. A search for the phrase naming the digest convention was run over the tool documents and, by an over-wide file pattern, over every Markdown file directly under `attacks/wave-23/`. That directory contains the report of the isolated dreaming seat that this seat was told never to open. The search program therefore opened that file. Its output was passed through a filter on the file name before display, the only line displayed came from `tools/OPERATIONAL_PROTOCOLS.md`, and no content of the isolated seat's report was displayed, read or used. No other search in this seat used a file pattern over `attacks/`.

## 10. Epistemic buckets

Tags are `[logical_type | verification_status | validity_scope]`. Everything is `unchecked`: one lineage, no independent audit. `exec: false` means the proof does not depend on a computation.

### LOAD-BEARING PROVED

Proofs are in the sections named. Inputs quoted from the literature are listed for each item; they are textbook facts quoted from memory.

- **P1. Lemma 2.1** `[theorem | unchecked | universal]`, `exec: false`. For odd $p$ and a prime $\ell\ne p$: $[\mathbb Z_p^{\times}:\overline{\langle\ell\rangle}]=\frac{p-1}{f}p^{s-1}$ with $f$ the order of $\ell$ modulo $p$ and $s=v_p(\ell^{p-1}-1)$. Inputs: structure of $\mathbb Z_p^{\times}$; decomposition groups in $\mathbb Q(\mu_{p^\infty})$.
- **P2. Proposition 3.1** `[theorem | unchecked | universal]`, `exec: false`. Cover-side and target-side Hurwitz inequalities for $k(C)(f^{1/n},(1-f)^{1/n})$, $n\ge4$ prime to the characteristic, with separability of $f$ required in the second only. The consequence $\deg f\le2g-2+r$ is Mason–Stothers and is not new; the split is the content. Excluded case tested in Remark 3.2: $f=u^{p_0}$ violates the second inequality and satisfies the first.
- **P3. Proposition 4.1** `[theorem | unchecked | universal]`, `exec: false`. $\log\operatorname{rd}(K_r(x))=(1-\frac1r)\log\operatorname{rad}^{\flat}_r(abc)+W$, $0\le W<3\log r$, for every odd prime $r$ and coprime $a+b=c$. Input: Serre's bound for the different exponent. A PARI computation on twelve triples with $r=3$ agrees; it covers no $r>3$.
- **P4. Proposition 4.2** `[equivalence | unchecked | universal]` and **Corollary 4.3** `[implication | unchecked | universal]`, `exec: false`. Transfer of constants in both directions between $h(x)\le(1+\varepsilon)\log\operatorname{rad}(abc)+C$ and $\log\operatorname{rd}(K_r(x))\ge\kappa h(x)-C'$. Non-vacuity: neither hypothesis is known to hold for any admissible constants, so both directions are implications between open statements. The premise of Corollary 4.3 is Row 02, which is open.
- **P5. Proposition 4.6** `[theorem | unchecked | universal]`, `exec: false`. $K_r(x)/\mathbb Q(\zeta_r)$ is unramified above $r$ if and only if $x$ and $1-x$ are $r$-th powers in $\mathbb Q_r$; for $r\nmid abc$ this is $a^{r-1}\equiv b^{r-1}\equiv c^{r-1}\pmod{r^2}$; then $W=\frac{r-2}{r-1}\log r$. Boundary: the three triples of the PARI list that satisfy the criterion are exactly the three with the least $W$.
- **P6. Proposition 5.1 and Corollary 5.2** `[counterexample | unchecked | class]`, `exec: false`. For $a=1$, $c=3^{2^k}$: $h-\log\operatorname{rad}(abc)>\log h-\frac12$; hence no bound $\log\operatorname{rd}(K_r(x))\ge(1-\frac1r)h(x)-C$. Unboundedness of $h-\log\operatorname{rad}$ is classical; the family and the explicit margin are elementary. A control family without the forced power of 2 shows no excess.
- **P7. Proposition 5.3** `[theorem | unchecked | universal]`, `exec: false`. $\deg\Delta\le6(2g-2+\deg N)$ for complex elliptic surfaces with a section and a singular fibre, as $2h^{2,0}\le b_2-\operatorname{rank}T$. Inputs: $c_2=12\chi$, $q=g$, independence of the trivial lattice, Kodaira's table, Hodge symmetry. The inequality is classical; the identification of height with $h^{2,0}$ of the module and of the conductor with its rank is the content.
- **P8. Theorem 6.1** `[theorem | unchecked | universal]`, `exec: false`. In $\mathbb F_q[t]$: $\delta_P(f)\equiv f'/P'\pmod P$; the degree identity for Wieferich places; total degree $\deg\operatorname{rad}(f)-1$ for squarefree $f$ of degree prime to $p_0$. Excluded case: $f'=0$. A brute-force control over 476 polynomials found no failure.
- **P9. Mean of the Wieferich mass** `[theorem | unchecked | universal]`, `exec: false`. For fixed $X$ the mean of $W_X(n)$ over $n\le N$ tends to $\sum_{p\le X}\frac{p-1}{p^2}\log p$.

### CONDITIONAL / PARTIAL / NUMERIC

- **N1. Test T1** (§6.3) `[conjecture | unchecked | finite_test]`, `exec: true`. In the range $2\le n\le5000$, $p\le2\cdot10^6$ the Wieferich mass has slope $-0.016\pm0.091$ on $\log\operatorname{rad}(n)$ and grows by about $\log10$ per decade of $p$. This is evidence against reading (FF) and for reading (RM); it proves neither. Gate for promotion: none available; no unconditional statement about a single $n$ is known.
- **N2. Kida instance** (§2.3). $\lambda^-(L)=2\cdot3^{\,v_3(\ell-1)-1}-2$ for $L=\mathbb Q(\zeta_3)k_\ell$. For general $\ell\equiv1\pmod3$ it is conditional on Kida's formula as quoted from memory (the set of primes $w$, the term $\delta$); the second route is a sketch that rests on a cited congruence. For $\ell\in\{7,13,19,31,37,43,73,109\}$ it is confirmed by exact computation of Bernoulli numbers `[theorem | unchecked | instance]`, `exec: true`, given the interpolation property of the 3-adic L-function and the relation $\lambda^-(L)=\lambda(\chi)+\lambda(\bar\chi)$, both cited. Missing for promotion of the general statement: a check of the quoted formula against a source.
- **N3. Shadows of Rows 04 and 10 at $p$** (§2.4). Conditional on the $p$-adic Artin conjecture as quoted. Missing: the exact hypotheses in the sources (order of the image prime to $p$; the treatment of the trivial constituent).
- **N4. Brauer–Siegel upper bound from Artin–Tate** (§5.3). Conditional on the formula as quoted and on finiteness of the Brauer group. The statement about the $p_0$-part and the slopes was not re-derived.
- **N5. Zero-count reading** (Remark 4.4). A sketch. The zero-counting formula has an error term of order $\log(|d_K|T^{[K:\mathbb Q]})$, which is of the size of the main term when $T$ is bounded. The statement "at least … zeros each" is exact for the main term only. Missing: a formulation with $T$ fixed and the error absorbed, for instance through a smooth test function in the explicit formula.
- **N6. Height conjecture and modular degree** (I-11). Conditional on the cited chain; the Manin constant and the primes with square dividing the conductor are not controlled here.
- **N7. Classification of the 41 rows** (§7). Heuristic; thirteen rows were classified without reading the file.

### HUNCHES & UNEXPLORED BRIDGES

- **Hu-1 (I-11).** The height of $M$ is the size of the adjoint of $M$ at the fixed point. For elliptic curves this is the cited link between the height conjecture and the modular degree. The transfer to the Kummer characters of $x$ and $1-x$ fails in the naive form (R6). The unexplored bridge is a lattice attached to $K_r(x)$ in which the class of the Fermat point $P_x$ has index $h(x)$.
- **Hu-2 (I-3).** A genus at $p$ beyond $\lambda$, with wild conductors as ramification terms and Proposition 4.6 as its first instance.
- **Hu-3 (I-4).** Hodge types for the zeros of $L(E,s)$ with regularized counts given by the Faltings height. It passes the isogeny test over $\mathbb Q$ and fails it over $\mathbb F_q(C)$.
- **Hu-4 (§7.2).** Proofs at one finite place reach count rows and never height rows.
- **Hu-5 (I-6).** The abc error term and the remainder of the zero count are both fluctuations of square-root size; Remark 4.4 would make one a case of the other.
- **Hu-6 (I-9, I-10).** Exponential abc bounds as lower bounds for conductors of Kummer characters; uniform point counts as class-group statements for $K_r(x)$.
- **Hu-7 (§6.3).** The range $10^3\le p<10^4$ has 222 Wieferich pairs for prime bases against 190.4 expected, 2.3 standard deviations. Probably chance.

### FAILED / REFUTED / NEGATIVE REGISTER

- **R1. Fermat quotients as reductions of one differential over $\mathbb Z$.** Claim: the Wieferich primes of $n$ have finite mass $\log\operatorname{rad}(n)+O(1)$. Outcome: rejected by the test of §6.3 `[conjecture | refuted | finite_test]`. Scope: the range computed; this is numerical evidence and not a proof that the mass diverges for any single $n$.
- **R2. A Hurwitz inequality over $\mathbb Q$ with constant error.** Refuted by Proposition 5.1 (classical). Scope: any inequality $h(x)\le\log\operatorname{rad}(abc)+C$, and by Corollary 5.2 any bound $\log\operatorname{rd}(K_r(x))\ge(1-\frac1r)h(x)-C$.
- **R3. The package $(\Gamma_v,\deg_v,X_v)$ as sufficient for Walls 1 and 3.** Refuted in the function-field model by Remark 3.2 and Remark 5.4: the Frobenius pull-back leaves the module with its Galois action unchanged and multiplies the height. Scope: any mechanism that uses only an $\ell$-adic module with Frobenius and correspondences. This agrees with the existing kill of `CLM-W21-E5R1-006` and adds the location (the target-side inequality) and the positive form (Proposition 5.3).
- **R4. Entropy of $x$ as a height** (I-1), **the trial form of abc at $p$** (I-2), **the Lefschetz factor** (I-7). Each fails for the same reason: the candidate quantity either has no product formula or is annihilated by it. Scope: the specific forms tried.
- **R5. I-4 with the discriminant.** The division of zeros cannot have counts $\frac1{12}\log|\Delta_E|$, because the zeros depend on the isogeny class only and the discriminant does not, even up to a bounded term. Scope: this normalization; the form with the Faltings height survives.
- **R6. The height of $x$ as the order of an adjoint Selmer group of its Kummer characters.** The deformation ring of a character unramified outside $S$ is the group ring of a ray class group and depends on $r$ and $S$ only. Scope: the adjoint of the one-dimensional characters; the form through the Fermat point $P_x$ is not touched.

No row of `attacks/wave-20/ACTIVE_ERRATA.md` was written, because this seat may not edit tracked files. R1 and R3 are the two entries for which a row would be appropriate if the manuscript is landed.

### DO-NOT-REDO & KILL CRITERIA

- Do not repeat the regression of Wieferich mass on $\log\operatorname{rad}$ for $n\le5000$, $p\le2\cdot10^6$: the outcome is in §6.3 and the scripts are in `w24_frontier_dreaming_d1/`.
- Do not look for the target-side inequality in a module with Frobenius alone (Remark 3.2).
- Do not state a zero-type or L-function reading of the height with the minimal discriminant; use the Faltings height (R5).
- Do not sum an adelic quantity attached to a single rational number and expect an inequality: I-1 and I-7 both reduce to the product formula.
- IF a run of T1 to $X=10^8$ shows the number of Wieferich pairs in the top decade below the (RM) expectation by more than four standard deviations, THEN reopen reading (FF) in a weakened form.
- IF a proof at a single finite place gives a height bound for one of Rows 26, 15, 16, 18 or the bound clauses of Row 32, THEN §7.2 is refuted.
- Do not look for $h(x)$ in the deformation theory of the characters $\chi_x$, $\chi_{1-x}$ (R6).
- IF a lattice attached to $K_r(x)$ is proposed for Hu-1, THEN test it first on the three triples of §4 with the least $W$ and on $1+8=9$, where the degree drops to 6; an index that does not change with the degree is not the height.
- Do not recompute $\lambda$ for cubic characters of conductor $\ell\le109$ at $p=3$; §2.3 has eight primes. IF the same computation for a prime $p\ge5$, where $\lambda^-(\mathbb Q(\zeta_p))$ can be positive, disagrees with the worked instance, THEN the quoted form of Kida's formula or its use in §2.3 is wrong and the cover row of §2.2 must be corrected.
- IF two $p$-extensions of CM fields have equal $\lambda^-$ and tame data, different wild conductors at $p$, and Iwasawa modules that agree in every invariant, THEN Hu-2 is dead.

```yaml
completion_record:
  proved: "P1 Lemma 2.1 [theorem|unchecked|universal]; P2 Prop 3.1 two Hurwitz inequalities [theorem|unchecked|universal]; P3 Prop 4.1 root discriminant of the Fermat fibre field [theorem|unchecked|universal]; P4 Prop 4.2 abc equivalent to a root-discriminant lower bound with explicit constants [equivalence|unchecked|universal] and Cor 4.3 from Row 02 [implication|unchecked|universal]; P5 Prop 4.6 wild term equals Fermat-quotient condition [theorem|unchecked|universal]; P6 Prop 5.1 and Cor 5.2 explicit family with h - log rad > log h - 1/2 [counterexample|unchecked|class]; P7 Prop 5.3 Szpiro over complex function fields as Hodge symmetry [theorem|unchecked|universal]; P8 Thm 6.1 Fermat quotients in F_q[t] are f'/P' [theorem|unchecked|universal]; P9 mean Wieferich mass [theorem|unchecked|universal]. All exec false. No archive row is proved."
  open_assumptions: "N1 T1 is a finite test (n <= 5000, p <= 2e6). N2 Kida instance: confirmed by exact Bernoulli computation for eight primes l <= 109 at p = 3, general case rests on Kida's formula quoted from memory. N3 p-adic Artin shadows rest on theorems quoted from memory; smallest gate: check the quoted statements against sources. N4 Artin-Tate bound as quoted. N5 zero-count reading holds for the main term only. N6 height conjecture versus modular degree as cited. N7 the classification of the 41 rows is heuristic and 13 rows were not read."
  hunches: "Hu-1 height of M is the size of the adjoint of M (elliptic curves: modular degree; naive form fails for Kummer characters, form through the Fermat point open); Hu-2 a genus at p beyond lambda with wild conductors; Hu-3 Hodge types for zeros normalized by the Faltings height; Hu-4 single-place proofs reach counts and not heights; Hu-5 abc error and S(T) as fluctuations; Hu-6 exponential abc as conductor bounds for Kummer characters, uniform counts as class-group statements; Hu-7 a 2.3 sigma excess of Wieferich pairs for 1e3 <= p < 1e4."
  refuted: "R1 Fermat quotients over Z as reductions of one differential with finite Wieferich mass log rad(n)+O(1): rejected numerically in the range computed (slope -0.016 +- 0.091 against +1; mass grows log 10 per decade), not a proof. R2 Hurwitz inequality over Q with constant error (Prop 5.1, classical). R3 a module with group action alone as sufficient for Walls 1 and 3: Frobenius pull-back argument (Remarks 3.2, 5.4), in agreement with the existing kill of CLM-W21-E5R1-006. R4 entropy, trial abc at p, Lefschetz factor: product formula. R5 zero types normalized by the discriminant: isogeny. R6 h(x) as an adjoint Selmer order of the Kummer characters: the deformation ring depends on r and S only. No errata row written (tracked file)."
  do_not_redo: "Do not repeat T1 in the same range; do not seek the target-side inequality in a module with Frobenius alone; use the Faltings height and not the discriminant in L-function readings; adelic sums over one rational number reduce to the product formula. IF T1 to 1e8 shows a deficit over four sigma in the top decade THEN reopen FF. IF a single-place proof gives a height bound for Rows 26, 15, 16, 18 THEN section 7.2 is refuted. Do not look for h(x) in the deformation theory of the Kummer characters. IF the Kida instance fails for some p >= 5 THEN correct section 2.3."
  gate_c_delta: "0/6"
  research_leverage: "LOW — exact reformulations (abc as a root-discriminant bound for Fermat fibre fields, Szpiro as Hodge symmetry) and one negative numerical test; OBS-NS1-COMMON is not met; the possible leverage is in hunch Hu-1, which is unproved and already fails in its naive form for Kummer characters."
  audit_needed: "Props 4.1, 4.2 and 4.6 (wild bound, constants, local criterion); Prop 5.3 (the cited inputs); Thm 6.1; the quoted forms of Kida's formula and of the p-adic Artin conjecture in sections 2.3 and 2.4; scripts t1_fast.py, t1_ranges.py, t1_ffctrl.py, p41_check.gp, p51_check.py, kida_check.py."
  next_attack: "Hu-1 through the Fermat point: for r = 3 and the twelve triples of section 4, compute the Mordell-Weil lattice generated by P_x and its conjugates on the Jacobian of the cubic Fermat curve over K_3(x) (an elliptic curve of conductor 27) and test whether an index or regulator tracks h(x) rather than rad(abc)."
  deliverables_sha256:
    report: "attacks/wave-24/fable52_w24_frontier_dreaming_d1.md 42040dc92684f099b063af2082c1a02007651ee5152a616e8c4d229950bb4581"
    verifier: "none"
    inbox: "none"
```

The `report` digest follows the zeros convention: it is the SHA-256 of this file with the 64 hexadecimal digits of that field replaced by zeros.
