# Scientific Coach Review #5 (Fable) and Cut-5 reassessment, Fable half

**Seat.** Fable 5.2 Bedrock, fresh context, 13 December 2026. Rotation `GPT/Sol -> Carbon -> Fable`, Cut-5 pair Fable + Carbon. Repository HEAD when I started: `8912bd39`; when the mathematics and the decisions were fixed: `d6772397`; at the last sweep: `ab90996a` (other seats committed throughout; see §7 for what I looked at afterwards).

**Read in full.** The brief `coach5_brief_20261213_1455z.md`; `CP-W1-019`, `CP-W1-022`, `CP-W1-023`; `CP-W2-012`, `CP-W2-015`; `fable52_w21_foundational_epoch3_r2.md`; trusted docs `107.md`, `379.md`; the archive statements `EffectiveSubspace.lean`, `ArtinHolomorphy.lean`, `DedekindConjecture.lean`, `AbcInequalityRationals.lean`; the trusted comparator `EffectiveABC.lean`. **Read in part.** `CP-W1-014` (lines 1–40), `CP-W1-015` (lines 1–80), scope lines of `CP-W1-017/018/020/024/025/026` and `CP-W2-001/016/017`, grep hits in `CP-W2-002/008` and the S31–S34 triage, `LANE_COMPLETION_SCHEMA.md` (lines 1–80).

**Ran.** Read-only Tier-0 queries (`math_graph.py kill` for four phrases, `alias`, `stale`), one Tier-1 `ee search`, and three sanity scripts in the scratch directory the brief names (`local-replay`, outside the repository), each under one second: `w1_row18_conic_check.py` (exact integers), `w2_binary_icosahedral_check.py` and `w1_trinomial_condition_check.py` (floating point). No tracked file edited, no commit, no `.ee/` write, nothing deleted, no `private-archive`, `.secret`, `private-archive` or `private-archive` path opened. Wiki lines were shown only through the usual line filter.

**Status of everything below.** Single lineage, `unchecked`, no independent audit. Gate C and Gate D change zero. The trusted statements of `openai/math@0a7d702b` are used as the ledger classifies them (`[trusted_external_import]`); I did not verify them, and the comparator declarations I read end in `sorry`.

## 0. Answers in brief

1. **Wall 1.** (a) Solvability is the wrong boundary for `CP-W1-019`. An $A_5$ quintic already has the fee $625(1+\delta+\ell)$ through its one-step tower. The exact invariant of the tower certificate is group-theoretic: if an overfield has a tower with relative degrees at most $b$, every composition factor of the Galois group is a section of $S_b$ (Proposition B1), so degree-$d$ fields with group $A_d$ or $S_d$ pay at least $d^4$, and they have no radical certificate at all. The smallest mechanism that could go further is a third certificate with a sparse wrap-around relation, with the pilot $x^d-x-1$ (hunch Y1, with a kill test and a numerical test that passes). (b) There is no cut to find on the conic. A normal of height at most $1024$ forces $C\le2e^{1024}$ (Lemma A1), so on the connected conic Row 18 is exactly a height inequality of abc type (Proposition A2). Row 18 implies weak abc with exponent $2^{2^{567}-1}$ (Corollary A3), and Row 2 implies the conic slice of Row 18 for every $n\le43$ (Proposition A4). The trusted effective abc does not reach it at the printed size (Remark A5).
2. **Wall 2.** The constraint is explicit and unconditional: the central sign of a split prime is the value of one quartic Hecke character $\psi_4$ of the sextic resolvent field $K_6$, with $\psi_4^2$ the character of $K_{12}/K_6$; equivalently $\mathrm{Sym}^5\rho=\rho\otimes\chi_3'=\mathrm{Ind}_{K_6}\psi_4$ and $\rho\otimes\rho_5=\mathrm{Ind}_{K_{10}}\psi_4'$ (Theorem S2). Every sparse switch violates it, and anything that satisfies it is a quadratic twist. The mixed sum of `CP-W2-012` sees it exactly after base change and still cannot use it: the central-sign prime sum equals $\tfrac1{30}$ of the doublet trace sum plus two Hecke sums (Proposition S3), so "sign reciprocity" at the precision needed is the target itself, and the range the mixed sum needs is a level of distribution of one half (Remark S5).
3. **Synthesis.** Not one principle. Walls 2 and 3 share a formal kernel (Artin reciprocity for a cyclic extension of prime-power degree, read at its second digit; table in §1.4). Wall 1 is of a different type: every symbol reciprocity is identically trivial on $A+B=C$ by the Steinberg relation (Lemma X1), and what Row 18 asks there is a size bound. The metric spectrum is a statement about tensors over every field and carries no arithmetic of $\mathbb Z$ (Remark X3).
4. **Cut-5.** Freeze: local-completion counterexamples and "sign reciprocity" as a separate Wall 2 target; further kills of the universal shared-factor class and searches for off-conic equations; Seat A's M1 and M2, and M3 on its present field, where the statement is already a theorem (Proposition S4). Amplify: the Row 2 / Row 18 arrow on the conic; the pair identity with a degree-6 denominator on a totally real field; the trinomial pilot. AWS Lean stays parked. Details in §6.

## 1. LOAD-BEARING PROVED

Tags are `[logical_type | verification_status | validity_scope]`. Proofs are complete on the page unless a cited theorem is named.

### 1.1 Wall 1, Row 18: the connected conic carries a height inequality

**Setting.** In `EffectiveSubspace.lean` take $K=\mathbb Q$, $r=3$, $R=4$, the forms $X,\ Y,\ Z,\ X+Y+Z$ (so `listHeight` is $0$, the discriminant term is $0$ and the cap on the normal is $4^3\cdot4^2=1024$), and the conic point of `CP-W1-022/023`
$$x=(A^2,\ AB,\ BC),\qquad A,B\ge1,\ \gcd(A,B)=1,\ C=A+B .$$
The four forms take the values $A^2,\ AB,\ BC,\ C^2$. Every coprime positive triple $A+B=C$ occurs. Write $h=\log\max(A^2,BC)$ for `affineHeight x`; then $C^2/4\le e^h\le C^2$. `singleBound 3 4 1 n` is $SB(n)=2^{e(n)}$ with $e(n)=2^{560}(n+1)^6(\lfloor\log_2(n+1)\rfloor+2)^7$, so $SB(0)=2^{2^{567}}$.

**Lemma A1 (rigidity of normals).** `[theorem | unchecked | universal]` If $y\in\mathbb Z^3$ is non-zero and $y\cdot x=0$, then $C\le2\max_i|y_i|$. Hence a normal of `affineHeight` at most $1024$ exists only if $C\le2e^{1024}$.

*Proof.* With $B=C-A$, $y\cdot x=(y_1-y_2)A^2+(y_2-y_3)AC+y_3C^2$. Reduce modulo $C$ and modulo $A$: $C\mid y_1-y_2$ and $A\mid y_3$. If $y_1\ne y_2$, then $C\le|y_1-y_2|$. If $y_1=y_2$, divide by $C$ to get $y_2A=-y_3B$, so $B\mid y_2$, $A\mid y_3$, and $y_2\ne0$ because $y\ne0$; then $C=A+B\le|y_3|+|y_2|$. The height in the statement is projective, so it is $\log\max|y_i|$ for the primitive integer multiple. $\square$

The plane $y=(B,B,-A)$ always contains $x$, so the bound is sharp up to the factor $2$. Consequence: on the conic there is no hyperplane left to find. The conclusion of Row 18 is false as soon as the threshold hypothesis `hlt` holds, since `hlt` forces $h>2^{2^{567}}$.

**Proposition A2 (exact form of Row 18 on the conic).** `[equivalence | unchecked | class]` For a finite set $T$ of primes, the smallest value of `leftHandSide` over all admissible frames satisfies
$$-\log\mathrm{LHS}_{\min}=3h+2\log C-\sum_{p\notin T}v_p(A^3B^2C^3)\log p .$$
Therefore Row 18, restricted to these inputs, is equivalent to

> **(ABC-18).** For all coprime $A+B=C$, all finite $T$ and all $n\ge0$: if $\ \sum_{p\notin T}v_p(A^3B^2C^3)\log p\le2\log C-\dfrac{h}{n+1}$, then $\ h\le SB(n)\Bigl(1+\sum_{p\in T}\log p\Bigr)$.

*Proof.* Any three of the four forms are independent, so a frame at a place is a choice of three values, and the product is smallest when the largest value is omitted. At infinity this omits $C^2$ and leaves $A^3B^2C\,e^{-3h}$. At $p\in T$ the valuations of the four values are $(2a,a,0,0)$, $(0,b,b,0)$ or $(0,0,c,2c)$ according to which of $A,B,C$ the prime divides; omitting a zero leaves $3a$, $2b$ or $3c$, which is $v_p(A^3B^2C^3)$. The sup norm of $x$ at $p$ is $1$. Multiply and use the product formula for $A^3B^2C^3$. The equivalence follows from Lemma A1: under `hlt` the conclusion fails, so Row 18 says exactly that `hle` and `hlt` never hold together. $\square$

For $T\supseteq\mathrm{supp}(ABC)$ the entrance holds for every $n$, because $h\le2\log C$. This is why `CP-W1-022` found entrance and threshold pulling against each other on $A=1$, $C=2^j$: with $T=\{2\}$ the left side is exactly critical, and with the full support the threshold is the abc inequality below.

**Corollary A3 (Row 18 implies weak abc).** `[implication | unchecked | universal]` Take $T=\mathrm{supp}(ABC)$ and $n=0$ in (ABC-18): for all coprime positive $A+B=C$,
$$C\le2\,\bigl(e\cdot\mathrm{rad}(ABC)\bigr)^{2^{2^{567}-1}} .$$
So no proof of Row 18 can avoid a polynomial abc inequality. This is a lower bound on the difficulty of Row 18, of a kind `CP-W1-019`'s "Archive check" does not state.

**Proposition A4 (Row 2 implies the conic slice for $n\le43$).** `[implication | unchecked | class]` Assume Row 2, that is $C\le K_m\,\mathrm{rad}(ABC)^{1+1/(m+1)}$ with $K_m=T_3(12m+90)$ for every $m$. Then (ABC-18) holds (i) for every $n$ when $T\supseteq\mathrm{supp}(ABC)$, and (ii) for every $T$ when $n\le43$.

*Proof.* Put $E=\sum_{p\notin T}v_p(A^3B^2C^3)\log p$ and $\Sigma=\sum_{p\in T}\log p$. Each prime of $ABC$ outside $T$ contributes at least $2\log p$ to $E$, so $\log\mathrm{rad}(ABC)\le\Sigma+E/2$. (i) Here $E=0$, and Row 2 at $m=0$ gives $h\le2\log C\le2\log K_0+4\Sigma$, which is below $SB(0)(1+\Sigma)$ since $\log K_0<2^{2^{90}}$. (ii) The entrance and $\log C\le h/2+\log2$ give $\log\mathrm{rad}\le\Sigma+\log2+\tfrac h2\bigl(1-\tfrac1{n+1}\bigr)$. Insert this into Row 2 at $m=n$ and use $\bigl(1+\tfrac1{n+1}\bigr)\bigl(1-\tfrac1{n+1}\bigr)=1-\tfrac1{(n+1)^2}$:
$$h\le2(n+1)^2(\log K_n+2)+4(n+1)^2\,\Sigma .$$
This is at most $SB(n)(1+\Sigma)$ when $2^{12n+90}+2+\lceil2\log_2(n+1)\rceil\le e(n)$. The inequality holds for $n\le43$ and fails for $n\ge44$ (at $n=43$ the two sides have binary logarithms $606$ and $612.4$; at $n=44$, $618$ and $612.6$). $\square$

Row 2 at an index $m<n$ cannot be used in (ii), because $(1+\tfrac1{m+1})(1-\tfrac1{n+1})<1$ needs $m\ge n$. The cause is the shape of the two printed constants: Row 2's is a triple exponential in $n$, Row 18's a single exponential of a polynomial in $n$.

### 1.2 Wall 1, Row 39: what a tower certificate can and cannot price

`CP-W1-019` prices a label field $L$ of degree $d$ by a radical generator ($\alpha^D\in\mathbb Q$, fee $\ell^4(1+\delta)$, $\ell=1+\log d$) or by a tower of length $h$ and largest relative degree $b$ (fee $h^2b^4(1+\delta+\ell)$), and its hunch is to take the infimum over overfields.

**Proposition B1 (the invariant of the tower fee).** `[theorem | unchecked | universal]` Let $G$ be the Galois group of the normal closure of $L$. If some overfield $L'\supseteq L$ has a tower from $\mathbb Q$ with all relative degrees at most $b$, then every composition factor of $G$ is a quotient of a subgroup of $S_b$; in particular its order divides $b!$. If $L'=\mathbb Q(\alpha)$ with $\alpha^D\in\mathbb Q$, then $G$ is metabelian.

*Proof.* Let $\Gamma$ be the group of the normal closure of $L'$ and $\Gamma=H_0>H_1>\dots>H_h$ the stabilisers of the tower. $\Gamma$ acts faithfully on $\Gamma/H_h$ and preserves the nested block systems $\Gamma/H_i$, so $\Gamma$ embeds in the iterated wreath product of $S_{b_1},\dots,S_{b_h}$ with $b_i\le b$. The class of finite groups whose composition factors are all sections of $S_b$ contains that wreath product and is closed under subgroups (intersect a composition series with the subgroup) and under quotients. $G$ is a quotient of $\Gamma$. For the radical case, $\mathbb Q(\alpha)\subseteq\mathbb Q(\zeta_D,a^{1/D})$ with $a=\alpha^D$, whose group lies in $\mathbb Z/D\rtimes(\mathbb Z/D)^\times$. $\square$

**Consequences.** (1) An $A_5$ quintic needs nothing new: the one-step tower has fee $625(1+\delta+\ell)$. Solvability does not enter `CP-W1-019`; only $b$ does. (2) A field of degree $d\ge5$ with group $A_d$ or $S_d$ has $b\ge d$ on every overfield, because $d!/2$ does not divide $b!$ for $b<d$; its best fee in the present language is at least $d^4$, against the polylogarithmic target that the checkpoint itself names as missing, and it has no radical overfield. (3) A cyclic field of prime degree $d$ also has $b\ge d$ on every overfield, but it lies in the radical field $\mathbb Q(\zeta_f)$. So the two certificates are complementary exactly along abelian composition factors, and the structural gap is the non-abelian composition factors of large minimal degree. (4) Solvable fields that are not metabelian and have a large prime composition factor (a cyclic degree-$p$ extension of a non-Galois cubic field) are priced by neither certificate cheaply; they would be priced by a tower whose steps may be relative radicals. I did not check that the transport proofs of `CP-W1-014/015` survive a relative radical step.

**Lemma B2 (covering radius, constants only).** `[theorem | unchecked | universal]` For every number field, the successive minima of $\mathcal O_L$ for the house norm satisfy $\lambda_d\le|\Delta_L|^{1/d}$, so the covering radius is at most $\tfrac d2|\Delta_L|^{1/d}$ and its logarithm at most $\delta+\log(d/2)$.

*Proof.* If $V,V'$ are $\mathbb Q$-subspaces of $L$ with $\dim V+\dim V'>d$, then the products $vv'$ span $L$: otherwise some $c\ne0$ has $\mathrm{Tr}(c\,vv')=0$ throughout, and $cV\perp V'$ contradicts non-degeneracy of the trace form. Apply this to the spans of the first $i$ and the first $d+1-i$ minimal vectors: $\lambda_d\le\lambda_i\lambda_{d+1-i}$. Multiply over $i=1,\dots,d$ and use Minkowski's second theorem, $\prod\lambda_i\le(2/\pi)^{r_2}|\Delta_L|^{1/2}$. $\square$

This replaces the $2\delta+\log(512d^4)$ I read in `CP-W1-014` by $\delta+\log(d/2)$. It does not touch the $b^4$, which comes from the degree $s(b+1)$ of the horizontal curve.

### 1.3 Wall 2: the central sign is an abelian symbol over the sextic resolvent

**Setting.** $K/\mathbb Q$ is Galois with group $A_5$; $K_5,K_6,K_{10},K_{12}$ are the fixed fields of $A_4,D_5,S_3,C_5$. $\rho$ is a lift of the projective representation with image $\widetilde A_5=\mathrm{SL}_2(\mathbb F_5)$ (such a lift exists only if Serre's obstruction vanishes, and then $K$ is totally real, because an involution of $A_5$ has only lifts of order four; for a general lift see the end of this subsection), $\rho'$ its conjugate under $\sqrt5\mapsto-\sqrt5$, $a_p=\mathrm{tr}\,\rho(\mathrm{Frob}_p)$. For $p$ split in $K$, $\rho(\mathrm{Frob}_p)=\varepsilon(p)I$ with $\varepsilon(p)=\pm1$: the central sign of `CP-W2-015`. The genuine characters of $\widetilde A_5$ are $\chi_2,\chi_2',\chi_{4g}=\mathrm{Sym}^3,\chi_6=\mathrm{Sym}^5$; those of $A_5$ are $1,\chi_3,\chi_3',\chi_4,\chi_5$.

**Lemma S1 (monomial identities).** `[theorem | unchecked | universal]` Let $\psi_4$, $\psi_4'$ be the faithful characters of the cyclic quotients of order four of $\mathrm{Dic}_5$ and $\mathrm{Dic}_3$ (the preimages of $D_5$ and $S_3$), $\chi_{10}$ a faithful character of $C_{10}$, and $\tau$ the restriction of $\chi_2$ to $\widetilde A_4$. Then
$$\mathrm{Ind}\,\psi_4=\chi_6=\chi_2\chi_3',\qquad \mathrm{Ind}\,\psi_4'=\chi_{4g}+\chi_6=\chi_2\chi_5,\qquad \mathrm{Ind}\,\chi_{10}=\chi_2+\chi_{4g}+\chi_6,\qquad \mathrm{Ind}\,\tau=\chi_2+\chi_2'+\chi_6 ,$$
and $\psi_4^2$ is the quadratic character of $K_{12}/K_6$. Hence
$$\chi_2=\mathrm{Ind}_{K_{12}}\chi_{10}-\mathrm{Ind}_{K_{10}}\psi_4',\qquad \chi_2+\chi_2'=\mathrm{Ind}_{K_5}\tau-\mathrm{Ind}_{K_6}\psi_4 .$$

These are character computations in a group of order $120$; I checked them on the $120$ icosians. The lab already works with monomial lists for the spin sector (`CP-W2-008` names the order-ten, order-six and binary dihedral inductions and tetrahedral positivity), so I claim no novelty for S1. What I add is the reading of the first identity as a law for the sign, and Proposition S3.

**Theorem S2 (sign law and rigidity).** `[theorem | unchecked | class]`
(a) Via class field theory $\psi_4$ is a ray class character of $K_6$ of order four, and for every $p$ split in $K$ and every prime $\mathfrak p\mid p$ of $K_6$: $\ \varepsilon(p)=\psi_4(\mathfrak p)$.
(b) For every test function $F$ on primes, with $\eta_5(p)=+1,-1$ when $\rho(\mathrm{Frob}_p)$ has order $5,10$:
$$\text{(R6)}\qquad 6\sum_{p\ \mathrm{split}}\varepsilon(p)F(p)+\sum_{p:\ \text{proj. order }5}\eta_5(p)F(p)=\sum_{\mathfrak p\subset K_6,\ \deg1}\psi_4(\mathfrak p)F(N\mathfrak p),$$
$$\text{(R10)}\qquad 10\sum_{p\ \mathrm{split}}\varepsilon(p)F(p)-\sum_{p:\ \text{proj. order }3}a_pF(p)=\sum_{\mathfrak q\subset K_{10},\ \deg1}\psi_4'(\mathfrak q)F(N\mathfrak q).$$
(c) Let $s$ be a function from the primes split in $K$ to $\pm1$, and suppose the switched signs $s\varepsilon$ satisfy (R6) with some finite-order Hecke character $\psi'$ of $K_6$ with $\psi'^2=\psi_4^2$ in place of $\psi_4$. Then $s$ is the restriction of a quadratic Dirichlet character. In particular an $s$ that equals $1$ outside a set of split primes of relative density zero is identically $1$.

*Proof.* (a) $\mathrm{Frob}_{\mathfrak p}$ in $\mathrm{Dic}_5$ is the central element $\varepsilon(p)$, and $\psi_4(-1)=-1$. (b) The value of an induced character at $\mathrm{Frob}_p$ is the sum of the inducing character over the primes of degree one above $p$. By element order $1,2,3,4,5,6,10$ in $\widetilde A_5$ the values of $\chi_6$ are $6,-6,0,0,1,0,-1$ and those of $\chi_{4g}+\chi_6$ are $10,-10,1,0,0,-1,0$; the latter is $-a_p$ on the classes of projective order three. (c) Put $\nu=\psi'/\psi_4$, a quadratic character of $K_6$. Comparing coefficients at a split $p$ gives $\nu(\mathfrak p)=s(p)$ for all six $\mathfrak p\mid p$. So the restriction of $\nu$ to $K$ takes the same value at all conjugates of each prime of degree one, and by Chebotarev it is $A_5$-invariant. If it is non-trivial, it cuts out a quadratic extension $M/K$ that is Galois over $\mathbb Q$, a central extension of $A_5$ by $\mathbb Z/2$ whose restriction to $D_5$ carries the character $\nu$, non-trivial on the kernel; so that restriction splits. The class of $\widetilde A_5$ restricts to $\mathrm{Dic}_5$, which does not split. Hence $M=K(\sqrt D)$ with $D\in\mathbb Q$ and $s(p)=\chi_D(p)$. If $s=1$ on a set of split primes of full relative density, Chebotarev in $K(\sqrt D)$ makes $\chi_D$ trivial, so $s\equiv1$. $\square$

**Reading.** The constraint that separates a genuine representation from the paired switches of `CP-W2-015` is (R6), with (R10) as a second, independent law. Cohomologically: $\varepsilon$ is the image of the Frobenius of $\mathfrak p$ under $\psi_4$, whose existence needs the quadratic character of $K_{12}=K_6(\sqrt d)$ to have a quartic root, i.e. $(d,-1)_{K_6}=0$ (the Bockstein of that character); the full obstruction is Serre's, the second Stiefel–Whitney class of the trace form of $K_5$ (cited). The sign is not a Dirichlet character on the split primes, since that would split $\widetilde A_5$; so quadratic reciprocity over $\mathbb Q$ cannot express it, and the abelian law lives over $K_6$. Eliminating the split sum gives a law that needs no central element: $\ 3\sum_{\mathrm{ord}\,3}a_pF+5\sum_{\mathrm{ord}\,5}\eta_5F=5H_6(F)-3H_{10}(F)$, with $H_6,H_{10}$ the right sides above.

For a lift whose image contains more scalars, $\rho(\mathrm{Frob}_p)=z(p)I$ at split primes and $\mathrm{Sym}^5\rho$ is induced from a Hecke character $\Psi$ of $K_6$ with $\Psi(\mathfrak p)=z(p)^5$ (the span of $x^5,y^5$ is stable under the preimage of $D_5$ and splits into two characters). The argument of (c) is unchanged.

**Proposition S3 (the sign sum is the doublet sum).** `[theorem | unchecked | universal]` Let $E$ be the class function $+1$ at $1$, $-1$ at $-1$, zero elsewhere. Then
$$E=\tfrac1{60}\bigl(2\chi_2+2\chi_2'+4\chi_{4g}+6\chi_6\bigr)=\tfrac1{30}(\chi_2+\chi_2')+\tfrac1{15}\,\mathrm{Ind}\,\psi_4'+\tfrac1{30}\,\mathrm{Ind}\,\psi_4 ,$$
so for every $F$
$$\sum_{p\ \mathrm{split}}\varepsilon(p)F(p)=\tfrac1{30}\sum_p(a_p+a_p')F(p)+\tfrac1{15}H_{10}(F)+\tfrac1{30}H_6(F).$$
Likewise $(\chi_2-\chi_2')/\sqrt5$ is the signed indicator of the two classes of projective order five.

*Proof.* $\langle E,\chi\rangle=\chi(1)/60$ for genuine $\chi$ and $0$ otherwise; then use S1. $\square$

**Consequence (Rule 1: a renamed target earns nothing).** Any bound for sums of central signs over split primes at fixed conductor is, up to two Hecke sums over $K_6$ and $K_{10}$ that are under classical control, the same bound for the trace sum of the doublet pair. "Fixed-conductor central-sign reciprocity" is therefore the Artin target for $\rho\oplus\rho'$ under another name, with $2/15$ of the square norm of $E$ carried by the doublets. The open space is two-dimensional: the central sign and the asymmetry between the two classes of order five.

**Proposition S4 (the odd case is a theorem).** `[theorem | unchecked | class]` (cited, not proved here) If $K$ is not totally real, complex conjugation is a non-trivial involution of $A_5$, $\det\rho(c)=-1$, and $\rho\otimes\psi$ is modular for every Dirichlet $\psi$ (Khare–Wintenberger with Khare's reduction of the odd Artin conjecture to Serre's conjecture; Kisin). Then $L(\rho\otimes\psi)$ is entire, and so is $L(\chi_4)=\zeta_{K_5}/\zeta$ as a character twist of the Rankin–Selberg $L$-function of two weight-one cusp forms, which has no pole because $\chi_4$ is irreducible. The field $x^5-x^4+2x^2-2x+2$ of Seat A's Proposition A has signature $(1,2)$. So on that field the statement that the common-zero criterion tests numerically is already known, and a ball-arithmetic certificate of it (baton item M3) would certify a theorem. Wall 2's open content at $A_5$ is the totally real case only. Cited from memory; the attribution needs a second reader.

### 1.4 Cross-wall: one exact lemma and a dictionary

**Lemma X1 (symbols vanish on the abc locus).** `[theorem | unchecked | universal]` For $A+B=C$ the Steinberg relation gives $\{A/C,\,B/C\}=0$ in $K_2(\mathbb Q)$. Every tame symbol, Hilbert symbol and power residue symbol of the pair $(A/C,B/C)$ is therefore trivial at every place, for every triple.

A reciprocity law is a relation among local symbols of one global class. On the conic every local symbol is already trivial, so no law of that type constrains anything there. What Row 18 asks on the conic is the size of the class-zero pair, which is Proposition A2. The first object that is not a symbol is the additive carry $(A^p+B^p-C^p)/p$, and `CP-W1-023` shows that the universal shared-factor Witt tests see only the conic at every length.

| | Wall 2 (Rows 4, 10) | Wall 3 (Row 25, Seat A) | Wall 1 (Rows 2, 18, 39) |
| --- | --- | --- | --- |
| Local datum at a prime | central sign $\varepsilon(p)$ | component $k_\ell(R)$ with weight $\tfrac12a_\ell^2$ | valuations of $A,B,C$ |
| Global law | Artin symbol of $\mathfrak p$ in a cyclic quartic extension of $K_6$ | $\sum_\ell w_\ell\,q_5(\ell)(k_\ell-k_5)^2$, with $q_5(\ell)$ the Artin symbol of $\ell$ in the first layer of the cyclotomic $\mathbb Z_5$-extension | none: all symbols trivial (X1) |
| Base of the abelian law | $K_6$, changes with the field | $\mathbb Q$, fixed | n/a |
| What is open | cancellation in the doublet (S3) | none in the first two digits (Seat A's theorems, unaudited) | a size bound (A2, A3) |

So Walls 2 and 3 are two instances of Artin reciprocity for a cyclic extension of prime-power degree, read at its second digit. The instance over $\mathbb Q$ is settled in its first two digits by Seat A's theorems (unaudited); the instance over $K_6$ is explicit (S2) and still does not give Wall 2, because the wall is analytic (S3). Wall 1 is not an instance.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**Remark A5 (the trusted effective abc does not reach the conic slice).** `CONDITIONAL on the import` In `EffectiveABC.lean`, `log_radical_bound` starts at $\log c\ge$ `heightThreshold` $(\eta)$ with $\eta<\tfrac12$, and $\log_2\log_2$ of that threshold is at least $3\cdot2^{50\cdot128001}$; $\log_2\log_2 SB(0)$ is $567$. Above the threshold the import gives $h<4\log\mathrm{rad}(ABC)$, far more than needed. Between $SB(0)(1+\log2)$ and the threshold it gives nothing, and there (ABC-18) with full $T$ demands $\log\mathrm{rad}(ABC)\ge h/2^{2^{567}}-1$. `explicit_abc_bound` has the same threshold inside its multiplier, and I found no declaration in that file with a smaller explicit one. So the residual of Row 18 on the conic at $n=0$ is a statement about a bounded but astronomically long window of heights. It is of the same kind as the gap between Row 2's printed constant and the import, and Proposition A4(i) shows it is implied by Row 2 at $n=0$.

**The window for $n\ge44$.** `PARTIAL` For $n\ge44$ and $T\not\supseteq\mathrm{supp}(ABC)$, Proposition A4 leaves the heights $SB(n)(1+\Sigma)<h\le2(n+1)^2(\log K_n+2)+4(n+1)^2\Sigma$ for triples that meet the entrance at $n$ but not at $43$. There (ABC-18) is an abc inequality with exponent $1+\tfrac1{n+1}$ and a multiplier $\exp(SB(n))$ that is smaller than Row 2's $K_n$. This is the only part of Row 18 on the conic that Row 2 as printed does not give. The bound $43$ belongs to my deduction, not to the rows; a better deduction could move it.

**Remark S5 (what the mixed sum of `CP-W2-012` can see).** `PARTIAL` The mixed array is linear in $a_p$ at the free prime, with character $\psi(p)\overline{\psi(nk)}$. (i) By S1 it is exactly a difference of two abelian sums, over primes of degree one of $K_{12}$ with $\chi_{10}\cdot\psi\circ N$ and of $K_{10}$ with $\psi_4'\cdot\psi\circ N$; in that form (R6) and (R10) are built in, so base change does see the constraint. (ii) Rankin–Selberg and large-sieve inputs do not: the switched data is the genuine data with $\psi(p)$ replaced by $\psi(p)s(p)$, $|s|=1$, and every $\ell^2$ quantity is unchanged. (iii) Quadratic reciprocity over $\mathbb Q$ does not, by S2. (iv) Using (i) needs prime sums of Hecke characters of $K_{12}$ whose conductor has norm about $m^{12}$ at length about $m^2$ (I read rows $X\le m<2X$ and free primes up to a fixed power of $X$; I did not check the range past the definitions in §1 of the checkpoint). Summing over $\psi$ turns this into $a_p$ in progressions to moduli of size $X$ with $p$ near $X^2$, which is level of distribution one half. Unconditional control of Hecke prime sums stops below that. So the constraint is visible and exact, and it does not make the estimate easier; `CP-W2-012`'s next attack "using arithmetic reciprocity" should expect the barrier of the generalised Riemann hypothesis in the form of a level of distribution, not a missing identity.

**Smallest remaining obligations.**
- **W1-MIN.** (ABC-18) on the two windows above. Relative to Row 2 only the window for $n\ge44$ remains. Off the conic, the same analysis for general $x$ under the forms $X,Y,Z,X+Y+Z$ is not done; there a bounded normal can exist, and the row has a second kind of content.
- **W2-MIN.** For totally real $K$ and every Dirichlet $\psi$: every zero of $L(s,\psi_4\cdot\psi\circ N_{K_6})$ is a zero of $L(s,\tau\otimes\psi\circ N_{K_5})$ of at least the same multiplicity. The numerator is automorphic on $\mathrm{GL}_2$ over $K_5$ (Langlands, tetrahedral case, cited), the denominator is a Hecke $L$-function. This is the pair $\rho\oplus\rho'$; the single doublet needs $K_{12}$ over $K_{10}$ instead. The denominator of degree $6$ is the smallest available: $D_5$ is the largest subgroup of $A_5$ whose preimage has a character that is non-trivial on the centre.

**Remark X3 (metric spectrum).** `CONDITIONAL on the import` 107 and 379 are statements over every field. With pair bits priced at $1$ on a unit equilateral triangle, the Euclidean price of the three-site bit is $3/2$ and reproduces the subrank exponent $2$; the trusted $\omega=9/4$ forces, by Strassen's duality (cited), spectral points where the three-site bit costs $4/3$, that is $8/9$ of the half perimeter. This is geometry of tensors. Over $\mathbb C$ the structure tensor of $\mathbb C[\mathbb Z/n]$ is a unit tensor, so the arithmetic of $n$ is invisible there.

**Sharp test for any proposed bridge to Wall 1.** State the bridge over $\mathbb F_p[t]$. The abc inequality fails there (apply Frobenius to any solution), while 107 and 379 hold verbatim over $\mathbb F_p$. A bridge that does not use an input that fails in characteristic $p$ is refuted by the Frobenius family. `CP-W1-019` records the same test for its own network.

**Cited, not proved here.** Khare–Wintenberger, Khare, Kisin (odd Artin in degree two); Langlands (tetrahedral base change over a number field); Serre (trace form); Strassen (duality); Minkowski's second theorem; that $x^d-x-1$ has group $S_d$ (Selmer, Osada). All from memory.

## 3. HUNCHES & UNEXPLORED BRIDGES

**Y1 (a third certificate: sparse wrap-around).** A radical generator is cheap because multiplication by $\alpha$ is a monomial matrix in the power basis: one wrap-around entry. The next case is $\alpha^d=\alpha+1$: a shift plus two wrap-around entries. The field $\mathbb Q[x]/(x^d-x-1)$ has group $S_d$, so by B1 its tower fee is at least $d^4$ on every overfield and it has no radical overfield; its $\delta$ is at most about $\log d$. Question: does the central transport of the first certificate hold for labels in $\mathbb Z[\alpha]$ at log row price $q\,C_1(J+\ell^A(1+\delta))$? **Kill test:** go through the proof of the radical transport and mark every use of $\alpha^D\in\mathbb Q$. If one of them needs the multiplication table to be monomial (and not merely sparse with bounded entries), Y1 is dead and the gap of B1 is structural for this method. **Positive test, run:** the embedding matrix of $1,\alpha,\dots,\alpha^{d-1}$ is well conditioned. In floating point its condition number is $3.0$ at $d=5$, $10.0$ at $d=32$ and $28.7$ at $d=128$, about $d^{0.69}$, and the conjugates of $\alpha^{d-1}$ have absolute value between $0.028$ and $2$ at $d=128$. So the power basis of this field is almost orthogonal, as for a radical field. This is numerical evidence for $d\le128$, no proof.

**Y2 (relative radical steps).** Allow a tower step $F_{i+1}=F_i(\beta)$, $\beta^D\in F_i$, at the radical price. With B1 this would price every solvable field after adjoining roots of unity, and would leave exactly the non-abelian composition factors. Unchecked against `CP-W1-014/015`.

**Y3 (use the laws as hard inputs).** Any class of completions in the Phase 2 lab that is required to satisfy (R6) and (R10) contains only quadratic twists of the genuine object, by S2(c). If the terminal test can be reformulated to consume $H_6$ and $H_{10}$ as known inputs, the counterexample family of `CP-W2-015` leaves its domain. Whether the reformulated test is still provable is the content of W2-MIN.

**Y4 (carries).** The one candidate for a common object of Walls 1 and 3 is the additive carry $(A^p+B^p-C^p)/p$ against Seat A's Fermat quotients. Lemma X1 says it cannot be a symbol; `CP-W1-023` says the universal Witt tests do not see it off the conic. I have no statement to test.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

- **"Fixed-conductor central-sign reciprocity is an input for Wall 2."** Refuted as a separate target by S3: it is the doublet sum plus two Hecke sums.
- **"Non-solvable fields are the barrier for `CP-W1-019`."** Wrong boundary. $A_5$ quintics cost a constant; cyclic fields of prime degree hit the same tower bound as $S_d$ fields. The invariant is B1.
- **"A cut for Row 18 on the conic."** There is none (A1).
- **"Row 18 on the conic follows from the trusted effective abc."** Fails on the window of A5.
- **M3 on the present field.** The target statement is a theorem there (S4).
- **"One structural principle behind the four walls."** Refuted in the strong form by X1 and the characteristic-$p$ test. What survives is the dictionary of §1.4 between Walls 2 and 3.
- **My own failed attempt.** I tried to show that the switched data of `CP-W2-015` admits no fit with a bounded number of negative positions once the Hecke zero measure of $K_{10}$ is added to the model. The lower bound $\gg K/\log N$ of the checkpoint does not decide this; open.
- **Proposed errata rows (not written; I edit no tracked file).** (1) The Row 18 line of the "Archive check" in `CP-W1-019/022`: on the conic the entrance is the explicit inequality of A2 and the row is an abc-type height bound. (2) `CP-W2-012` next attack: the arithmetic reciprocity available is S2; see S5 for its range. (3) Seat A baton M3: the field is odd.

## 5. DO-NOT-REDO & KILL CRITERIA

- IF a lane proposes another universal shared-factor Witt test or another avoidance equation for the conic, THEN stop: `CP-W1-022/023` close the class, and A1 shows that the conclusion of Row 18 is unreachable there by any cut.
- IF a lane proposes a local or Euler-completion counterexample for Wall 2, THEN first test it against (R6) and (R10). If it violates them it is a counterexample to a framework, not to the arithmetic; if it satisfies them it is a quadratic twist.
- IF a lane proposes to bound central-sign sums at fixed conductor, THEN it is bounding $\sum(a_p+a_p')F(p)$; say so and compare with what is known for that sum.
- IF a numerical test of the common-zero criterion is planned, THEN check the signature first; on a field that is not totally real the result is known.
- IF a new field certificate is proposed for Wall 1, THEN compute its fee on $x^d-x-1$ before anything else. A fee of $d^4$ or more means no progress over the trivial tower.
- KILL A2 by one triple and one $T$ where a brute-force minimum over frames differs from the formula. KILL S2 by one split prime of one field where the sign from a weight-one form or from the Frobenius in $\widetilde A_5$ differs from $\psi_4(\mathfrak p)$. KILL A4 by an error in the exponent comparison at $n=43,44$.

## 6. Cut-5 reassessment, Fable half

**Freeze.**
1. **Wall 2: completion counterexamples and "sign reciprocity" as a target.** `CP-W2-015` has done its job; S2(c) says every further switch either breaks (R6)/(R10) or is a quadratic twist, and S3 says the positive version of the target is the doublet sum. No further checkpoints of either kind.
2. **Wall 1: the universal shared-factor class and the search for off-conic equations.** Closed by `CP-W1-022/023`; A1 shows the hoped-for cut is not there. `CP-W1-019`'s network should also stop adding label types until a certificate beats $d^4$ on the trinomial pilot.
3. **Seat A, round 3 as drafted.** M1 (third digit) and M2 (third cusp at order seven) extend a law whose structure is settled by Theorems T, N, W; they add digits, and no row consumes them. M3 certifies a theorem (S4). Drop all three as drafted.

**Amplify.**
1. **The arrow Row 2 to Row 18 on the conic (cheap, exact).** Audit A1, A2, A4 with a second family; then extend A2 from the conic to all $x$ for the forms $X,Y,Z,X+Y+Z$ and decide whether the window for $n\ge44$ is real or an artefact of my deduction. Outcome either way is a sharp statement of how much of Row 18's connected test is abc, with its exact constants. This also gives the abc anchor a second consumer.
2. **Wall 2 on a totally real field, pair form.** Replace Seat A's M3 by: pick a totally real $A_5$ quintic from a table (I name none from memory; verify signature and group as in Proposition A(a)), compute $\psi_4$ on $K_6$ and the central signs at split primes, test (R6) and (R10) exactly, then set up the common-zero criterion for W2-MIN, where the outcome is not known in advance. This is the first instance in the programme where Wall 2 numerics test an open statement.
3. **Trinomial pilot for Row 39.** Run the kill test of Y1 on $x^d-x-1$ inside the Wall 1 lab: one pass through the radical transport proof marking each use of $\alpha^D\in\mathbb Q$. The conditioning test already passes. A death here is as valuable as a success, because with B1 it would make the $d^4$ fee a theorem about the method.

**AWS Lean: stay parked.** For `S32 PhaseTests` / Row 31 the triage itself records that S32 supplies no Lean term for `Computable b`, that `ArithmeticCharts` is excluded, and that neither submission discharges both arguments of its row. Row 31 is already counted as paper-closed, so a component run moves no counter and proves no new mathematics. **Unpark trigger:** the cross-family check of S32.1–3 against both quantifiers of `PhaseTests` that the triage requests has passed, and a paper construction of the remaining argument exists; then one component-only run with a fixed budget. I did not perform that check: the S32 response lies under a path this seat may not open.

**Seat A, round 3: pivot.** Use the round for Amplify 2, with Amplify 1's audit as the second item if capacity remains. The seat's strength is exact local computation on one explicit object, and both items are of that kind.

## 7. Limits of this review

- One lineage, one sitting, no audit. A1, A2 and A4 were checked by an exact-integer script on small ranges (frames by brute force on a few triples, normals by brute force for small caps, the exponent comparison at $n=43,44$); S1 and S3 on the icosians in floating point. S2(c), B1, B2, X1 are paper proofs only.
- No novelty sweep of the wiki or of earlier waves. I grepped the Wall 1 lab and the Row 18 lane for a weak-abc reading of the conic and found none; the Phase 2 lab has the monomial lists of S1. `CP-W1-024/025/026` and `CP-W2-016/017` landed while I worked and I read only their scope lines, so an overlap with them is possible.
- The range claim in S5(iv) and the description of `CP-W1-014`'s constants rest on partial reading.
- **Sweep after the decisions were fixed.** Commits up to `ab90996a` landed `CP-W1-027` to `CP-W1-030`, `CP-W2-018` to `CP-W2-020` and the Carbon half of Cut-5 (`carbon_w21_cut5_reassessment_1456z.md`). I read the scope lines of the checkpoints and grepped all of these files for the objects of this report (weak abc, Steinberg, $\psi_4$ and the sextic field, wreath products and composition factors, the trinomial, totally real fields, the odd case): no hit in the checkpoints. `CP-W1-028`'s limit line (no cheap certificate for every minimal field) is the gap B1 describes. The Carbon half agrees on AWS Lean (keep parked). It disagrees on Seat A: it puts M3 first, on the field $x^5-x^4+2x^2-2x+2$. I keep my recommendation; the disagreement turns on S4 alone, so the cheapest resolution is a second reader for the attribution in S4 before round 3 is dispatched.
- Nothing here changes Gate C or Gate D.

```yaml
completion_record:
  proved: "A1 [theorem|unchecked|universal]: a normal to (A^2,AB,BC) has sup norm >= C/2. A2 [equivalence|unchecked|class]: Row 18 on the connected conic is equivalent to (ABC-18), with -log LHS_min = 3h + 2 log C - sum_{p not in T} v_p(A^3B^2C^3) log p. A3 [implication|unchecked|universal]: Row 18 implies C <= 2 (e rad(ABC))^(2^(2^567-1)). A4 [implication|unchecked|class]: Row 2 implies (ABC-18) for full T at every n and for every T at n <= 43. B1 [theorem|unchecked|universal]: tower certificates on overfields force composition factors to be sections of S_b; radical overfields force a metabelian group. B2 [theorem|unchecked|universal]: covering radius of O_L at most (d/2)|Disc|^(1/d). S2 [theorem|unchecked|class]: central sign = psi_4(p) over K_6, laws (R6), (R10), rigidity up to quadratic twist. S3 [theorem|unchecked|universal]: the central-sign prime sum equals 1/30 of the doublet-pair trace sum plus two Hecke sums. X1 [theorem|unchecked|universal]: all symbols of (A/C,B/C) vanish."
  open_assumptions: "Trusted imports as classified by the ledger (EffectiveABC, 107, 379), not verified. Cited theorems from memory: Khare-Wintenberger/Khare/Kisin, Langlands tetrahedral, Serre trace form, Strassen duality, Minkowski II, Selmer/Osada. S5(iv) range read only from section 1 of CP-W2-012."
  hunches: "Y1 sparse wrap-around certificate on x^d-x-1 (conditioning passes numerically to d=128; kill test open). Y2 relative radical tower steps. Y3 (R6),(R10) as hard inputs of the terminal test. Y4 additive carry as the only candidate common object of Walls 1 and 3."
  refuted: "Central-sign reciprocity as a separate Wall 2 input (S3). Non-solvability as the barrier of CP-W1-019 (B1). A hyperplane cut for Row 18 on the conic (A1). Row 18 on the conic from the trusted effective abc (window of A5). One structural principle behind all four walls (X1 and the characteristic-p test)."
  do_not_redo: "Universal shared-factor Witt tests and conic avoidance equations. Wall 2 completion counterexamples not tested against (R6),(R10). Numerical common-zero tests on A_5 fields that are not totally real. New Wall 1 certificates not priced on x^d-x-1."
  gate_c_delta: "0/6 anchors, 0/41 files"
  research_leverage: "MEDIUM - no anchor moves; three steering changes with proofs: Row 18's connected conic is an abc-type height bound tied to Row 2 with exact constants, the Wall 2 sign target is the doublet target, and Seat A's M3 field is in the known case."
  audit_needed: "Second-family audit of A1, A2, A4 (frames, the T-dependence, the exponent comparison), of S2(c) (the splitting argument over D_5) and of the attribution in S4. Novelty sweep of the wiki for A3 and S3."
  next_attack: "Extend A2 off the conic to all x under X,Y,Z,X+Y+Z and settle the n >= 44 window; compute psi_4 and test (R6),(R10) on a totally real A_5 quintic, then the common-zero criterion for W2-MIN; run the Y1 kill test in the Wall 1 lab."
  deliverables_sha256:
    report: "attacks/coach_reviews/review_05_fable_20261213.md (digest in the handback to the coordinator; a file cannot hold its own digest)"
    verifier: "local-replay/w1_row18_conic_check.py 496b3e1bda6ef3e995c21f895e5af1fa24c38e3f2002128ce9d243efe39f0503; local-replay/w1_trinomial_condition_check.py a6dc69a7de1cafc4c4a9493e90b3bc4d4176d1c953bbaec64906f0b5e39edbcc; local-replay/w2_binary_icosahedral_check.py 2225d419fe10ce6d4b605901ed60899e078cf9c97b9bf56a7ed26f27cf6442ce"
    inbox: "none (no inbox entry was requested or made)"
```

**EE Feedback**
- Helpful: one Tier-1 `ee search` on the central lift surfaced `CLM-CP-W2-005`, the least spin doublet test of `CP-W2-001` and `CP-W1-022` with scope lines, and Tier-0 `kill` and `alias` gave the exact limit lines at once, which is how I learned early that the lab already uses monomial lists.
- Gap or noise: the brief's `ee recall "<text>" --workspace . --speed instant` is not valid syntax (`recall` takes path, symbol or diff selectors); the hits for a central-lift query did not include `CP-W2-015` itself or `CP-W2-008`'s inductions, and nothing in Tier 0 or Tier 1 could answer whether a weak-abc reading of the Row 18 conic already exists.
