# Wave 20 Stage-B hostile conceptual and structural referee: `openai/math` Families 382 (core) and 383 (Diophantine/geometric) at `0a7d702b` against the 41 unmodified archive statements

**Seat.** Fable 5.2 (max, Bedrock), independent hostile referee. **Date.** 2026-12-13. **Version.** Second, superseding a first version of the same day (§15). **Strict Gate C of the brief: 0/6, unchanged** (the ledger calls it Gate D since `4abe889`).

**External pin.** `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`, read-only on the AWS worker under `/home/ubuntu/ext_openai_math_0a7d702/src`. Line numbers are one-based lines of `preprints/<title>-December-11-2026/build/main.tex`. Abbreviations: **ATG** Arithmetic tensor geometry (8,156 lines), **ADC** Adelic comparison for tensors and Hodge filtrations (16,844), **ABC** The abc conjecture (7,129), **VOJ** Vojta's conjecture and strong Bombieri–Lang (9,427), **EZP** Effective Zilber–Pink for mixed Shimura varieties (13,307). `ADC:386` means line 386 of ADC. **MON** is Monodromy and algebraic relations among periods (10,231 lines, SHA-256 `b0c05095…5bfd`). It is not one of the five audited manuscripts. EZP adapts its arguments, and I read it only for its calls of the transport theorem.

**Archive.** `attacks/wave-15r/statements_only.tar`, 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, 41 `.lean` files, 7,424 lines. Not modified.

**Side effects.** No tracked file was edited, nothing was committed or pushed, no Lean or `.lake` build ran, and no file was removed locally or on the worker. All checks ran on AWS in `/home/ubuntu/w20_fable_openai_382_383_audit`.

**Internal base.** The task started at `7efd5b8`. While it ran the internal branch moved to `57c5dd7`, and the internal documents listed in §12 came to overlap this audit. They are credited there and I do not repeat their derivations.

**Policy change during the audit.** The operator issued `TRUST-OPENAI-GOOGLE-IMPORTS`: results at the pin are to be used as `[trusted_external_import]`, and the effort moves from refereeing the manuscripts to bridges into the archive. Sections 1 to 9 are the audit as it stood when the redirect arrived, and nothing in them was softened. Section 10 is the bridge work. The label is an assumption about premises. It verifies nothing. The strict counter of the brief stays 0/6. The ledger has since split the counter (`4abe889`): Gate C now allows trusted imports and stands at 1/6 anchors and 3/41 files closed on paper, and Gate D is the strict one. This report moves neither.

## 0. Bottom line

1. **No refutation and no credit.** At the depth reached I found no fatal error and no confirmed major gap in any of the five manuscripts, and I can certify none of their headline theorems. All five get `DEPENDENCY_UNAUDITED`. The strict counter stays 0/6.
2. **The part of Family 382 that I could referee line by line is correct, and it is ordinary.** In the order-two (matrix) case the comparison of ADC Theorem A is the power-mean inequality at each place plus the product formula, with a width increment $\lambda/2$ at infinity. ATG Lemma 16.3 is Minkowski plus Banaszczyk. Both survive every decoy with equality or within exact scope. Both also hold verbatim over $\mathbb F_q[t]$, where abc fails on Frobenius triples. So this layer cannot carry abc. If the papers prove abc, the proof lives in what is still unaudited: tensors of order at least three through the November 24 paper, and the Witt-vector count in ABC.
3. **The transport theorem of ADC Section H.1 is not what Family 383 calls.** ABC and VOJ never refer to Section H. EZP refers to it on 25 lines and to the theorem on none, in any citation style. It re-proves the two assertions it needs under weaker hypotheses: the profile of a seed (EZP:8076–8083, by re-running the proof of ADC Proposition H.10 with "no uniform compactness", EZP:8181–8182) and the comparison across packets (EZP:8512, proved in Section T for lists that grow with $k$). The Monodromy paper, outside this audit, does call the third assertion as a black box on three lines (MON:2541, 4997, 5865). So an audit of the theorem as stated bears on those three calls and on nothing in EZP.
   For its computable bound EZP needs every estimate with a standard threshold in every countably saturated model of a finite theory, and says itself that "merely importing an asymptotic theorem without its rate would not justify that step" (EZP:2396–2397). Its justification is a checklist of about 370 lines over ADC Sections D to H (EZP:6861–7231). A loss of uniformity would hide there. It is unaudited, and the Astra audit names the same gate.
4. **The archive constant `tower 3 (12n+90)` is out of reach of this proof.** The Lean statement has four exponentials on a linear function of $n$, the released TeX has six, the archive has three with slope 12. The extra exponential is the Witt length $s=2^{\lceil 64000/\eta\rceil}$. It is forced because the fourth-moment bound decays only like $4/h_m$ with $h_m$ a harmonic number (ABC:1087–1090, 6695–6696). Matching the archive needs $s^{50}\le 4n+30$, which fails for every $s\ge2$ and every $n<2.8\cdot10^{14}$. The Astra Lane 4 reports R9 and R10 analyse the Lean parameter records in more depth and reach the same conclusion (§5.1, §12).
5. **The Lean abc theorem is not the released TeX theorem.** Its docstring cites "Effective abc and exceptional hypersurfaces for higher sums". No preprint directory at the pin carries that title. The Lean cutoff is strictly smaller than the one in ABC Theorem A. A static scan of five solution closures (up to 13,808 files) finds no `sorry`, no custom axiom and no kernel bypass. Nobody on our side has replayed these in the kernel. That replay is the one decisive test and this audit was not allowed to run it.
6. **The prescribed constant $-60$ gives nothing one can check.** For the degree-154 form, VOJ Theorem A with $C=-60$ forces every integer point $[r:1]$ with $2\le|r|\le 188372349111934275660$ into the exceptional set. In the standard chart any valid solver output has at least $1.88\cdot10^{20}$ monomials.
7. **Archive: 0 of 41 statements follow from 382 + 383.** 11 fail first on printed constants, 22 on hypotheses, definitions or uniformity (most of these on constants too), 4 have no counterpart, 3 belong to Family 384, and 1 (`SkolemPositivity`) has a written conditional route through VOJ Theorem A that is on record elsewhere.
8. **Trusting the imports closes none of the ten rows named in the redirect, and the reason is now exact (§10).** The Lean abc theorem is literally the inequality of row 02 with `cutoff δ` in place of `tower 3 (12 * n + 90)`, and $T_4(50w+1)<\mathrm{cutoff}<T_4(50w+2)$ with $w=64000(n+3)$. The tolerance theorem of the same interface gives a smaller multiplier, also of four levels: `tower 4 (3200000 * n + 6400002)` for $n\ge1$. Lane 4 R11 has the exact analysis of that theorem, and a first version of this report missed it (§10.2, §15). The Q1 part of the quant-threshold report, which landed after that version, states the same smaller bin. At a fixed index the import leaves a finite band of triples, so each inequality of row 02 becomes a finite test (Intake 6 Batch D and R11 have this too). But every triple lies below the cutoff of the one inequality that decides it (Lane 4 R12 has this comparison too), and no instance of the interface at any other exponent gives a bound as strong as that inequality (R11 has the scalar form of this for the whole family of tolerances). The import proves only inequalities that follow from the deciding ones, so it settles no triple. From the index $2^{6400048}-8$ on it confines where a failure can lie, and no more. Over number fields the imports give every sharp inequality of rows 01 and 03 with a free intercept and no bound on it. Of the printed constants of rows 01 to 03 the import reaches one, the degree-one slice of the first conjunct of row 01 (R11 has it for a larger class of points), and an internal Lean arrow already shows that conjunct to be redundant. Row 39 is equivalent to its explicit clause by another internal Lean arrow, and that clause needs a size bound on the solver output, which the import does not give. Of its two qualitative halves the bounded-degree one follows up to a dictionary, and the unbounded one holds with a given exceptional set exactly when the constants of the unbounded import satisfy $C_u=O(u^{-B})$, which the import does not assert. Whole files that follow from the imports of Family 383 on paper, by the ledger at `4abe889`: rows 31 and 27. Both derivations are by other seats, and I checked neither.

## 1. Verdict table

Verdicts are for the manuscript as a whole. The third column lists what survived line-by-line reading here. "Unaudited" means I did not referee it, not that I doubt it. Under the policy of §10 the headline theorems of all five are carried as `[trusted_external_import]`. That label and these verdicts answer different questions.

| # | Manuscript, SHA-256 of `build/main.tex` | Verdict | Survives first pass here | Load that stays unaudited | Deciding lines |
|---|---|---|---|---|---|
| 1 | ATG `e2535996…dee23` | `DEPENDENCY_UNAUDITED` | Lemma 16.3 (ATG:5859–5918), statement and proof. The size function (ATG:5834–5837). Theorem 16.4 needs a certificate at every embedding (ATG:5931–5956). | Theorem 1.1 and Theorem 5.8 (ATG:234, 1279). They rest on the November 24 paper, cited on 56 lines (ATG:167 and 225 for its Theorems 1.1 and 5.3, ATG:413 for its Sections 2–16). Six further lines borrow constructions from "The matrix multiplication exponent is nine fourths" (ATG:213, 773, 3095, 3368, 4746, 5090). | ATG:1279, 5865, 5910 |
| 2 | ADC `d64a5cd8…49f9c` | `DEPENDENCY_UNAUDITED` | The rules of Theorem A (ADC:386–414) are mutually consistent and tight in the matrix case, including the $\lambda/2$ increment at infinity. No decoy violates them. Every hypothesis of Section H.1 is extracted in §4. | The proof of Theorem A for tensors of order at least three. Theorem A.1(1)–(3) with the unnormalized trace step (ADC:1367, 1439). The proof of the transport theorem (ADC:13976–16535). Two arguments imported from the nine-fourths paper (ADC:1573, 1818). | ADC:386, 1439, 13938, 13949 |
| 3 | ABC `107a6026…9a4a7` | `DEPENDENCY_UNAUDITED` | The citation graph with VOJ has no cycle at theorem level: Theorem A (ABC:128–137) is proved only by citing VOJ (ABC:4988, 5039), and VOJ uses only the lemmas of ABC (VOJ:366–368). The parameter chain of the quantitative appendix (ABC:6660–6800) is internally consistent. | The Witt count (ABC:1039–1100). The price interface that imports ADC (ABC:3498–3602, 3505–3727). The direct argument, which by its own account gives no upper bound (ABC:4960). | ABC:132, 1089, 4960, 6679 |
| 4 | VOJ `b507d860…7123a` | `DEPENDENCY_UNAUDITED` | The prescribed-constant clause (VOJ:264–265) follows formally from the theorem at tolerance $\epsilon/2$ and Northcott. The three-marks specialization (VOJ:308–345). The tower bookkeeping of Appendix A (VOJ:7888–7941). | Theorem A itself (VOJ:253–265): compactness plus proof search (VOJ:804), with no running-time bound (VOJ:287). Lemma 5.1, which imports ADC Theorem A.1(1)–(3) (VOJ:1485, 2161, 2209). The 71 lines that cite ABC. | VOJ:264, 287, 1485, 7899 |
| 5 | EZP `d132cbdc…00b12` | `DEPENDENCY_UNAUDITED` | The proof-search lemma (EZP:2310–2348) is a correct compactness argument. Otherwise nothing beyond the hypothesis comparison of §4.4. | The uniform grid lemma with standard constants (EZP:6842–7231). The seed profile (EZP:8076–8270). The availability theorem (EZP:6531–6570) and Section T (EZP:8649 onward). 124 lines citing ADC, 98 citing the Monodromy paper, 2 citing ATG (EZP:505, 8731). | EZP:2397, 6549, 6842, 8086, 8181, 8660–8662 |

Full digests are in the verifier and in the completion record. No row is `FATAL_REFUTATION` or `MAJOR_GAP_FOUND`. No row is `SURVIVES_FIRST_PASS` either: in each manuscript the headline depends on material I did not referee.

## 2. Proof-skeleton DAG

```
Strassen 1988 · Zhou arXiv:2611.38525v3 · "Euclidean geometry in the asymptotic
spectrum of tensors" (Nov 24) · two arguments from the nine-fourths paper
        |  ATG: 56 lines cite the Nov 24 paper, 6 the nine-fourths paper
        v
ATG  Thm 1.1 (234), Thm 5.8 (1279)  -->  Lemma 16.3 (5859)  -->  Thm 16.4 (5931)
        |  ADC: 21 lines cite ATG, 4 the Nov 24 paper, 2 the nine-fourths paper
        v
ADC  Theorem A (386-414) --> A.1(1)-(3) (trace step 1367, 1439) --> ... --> H.1 transport (13949)
        |                         |                                   |
        |  ABC: 595, 3498-3602    |  VOJ: 653, 1485, 2161, 2209      |  EZP: 124 lines, none to the theorem
        v                         v                                   v
ABC  sections 2-12  <--71 lines--  VOJ  Lemma 5.1, obstruction (1345),     EZP  availability (6531),
     Witt count (1039-1100)             transfer (2232), thresholds (2795)      Section T (8649-8729)
        |                               Theorem A (253), Appendix A (7899)          |
        |  ABC Theorem A (128) cites VOJ at 4988 and 5039                           v
        v                               |                                   EZP Thm 1.1 (230), Thm 1.2 (240)
   abc with tow_6                       v
                              three marks (308), Thm B (404), Thm C (437)
```

Not drawn: the Monodromy paper. EZP cites it on 98 lines, and it calls the third assertion of the transport theorem on three lines (MON:2541, 4997, 5865).

| Step | Lines | What it needs |
|---|---|---|
| ABC Theorem A: $c\le\max\{\mathrm{tow}_6(10^{15}N),\operatorname{rad}(abc)^{1+\epsilon}\}$, $N=1+\lceil1/\epsilon\rceil$ | ABC:128–137 | VOJ Lemma 5.1 and (5.8) (ABC:4988), VOJ Appendix A Theorem A.1 (ABC:5039) |
| ABC direct argument, ineffective | ABC:410–412, 4960 | Witt count ABC:1039–1100 with $\Delta_m=4/h_m$ (ABC:1087–1090). Finite reduction ABC:1480. Prices ABC:3505, 3605, 3661, 3727 |
| ABC imports from Family 382 | ABC:595, 3498, 3538, 3544, 3602 | ADC. The Nov 24 paper at ABC:609, 3476, 3854, 3909, 4032 |
| ABC Theorems B and C (moving binary forms, curves) | ABC:188–197, 229–236 | "We do not claim effective error constants in these two theorems" (ABC:372) |
| ABC exceptional ranges, at most $\exp\exp\exp(C/\eta)$ | ABC:257–262, 6660–6800 | $s=2^{\lceil10^9/\eta\rceil}$ (ABC:6679), $4/h_{s-1}\le10^{-5}\epsilon$ (ABC:6696) |
| VOJ Theorem A, computable $Z$ and $C$ | VOJ:253–265 | Proof search VOJ:804. Obstruction theorem VOJ:1345. Helper primes VOJ:1389. Transfer VOJ:2232. Thresholds VOJ:2795 |
| VOJ import from Family 382 | VOJ:1485 | "Theorem A.1(1)–(3)" of ADC. Also VOJ:653, 2161, 2209. The Nov 24 paper once (VOJ:2170) |
| VOJ three marks | VOJ:308–345 | Theorem A on $\mathbb P^1$ with three points. Ramification loss bounded by the relative different |
| VOJ Appendix A, the six-level bound | VOJ:7888–7941, 7899–7906 | $s=2^{10^{10}N}$, $L=2^{2^{s^2}}$, $B=2^{2^{s^4}}$, $K=2^{B^5}$, $X=K^{20}B$, $H>2^{X^3}$ |
| VOJ Theorem 13.1, geometric bound | VOJ:6772 | No Family 382 input (verified by the Carbon and Astra audits of §12, not by me) |
| EZP Theorems 1.1 and 1.2 | EZP:230–246 | Search EZP:495 and the proof-search lemma EZP:2310. Ultrapower regime EZP:2244 and the second regime EZP:2285. Period theorem EZP:2831. Uniform grid EZP:6842. Availability EZP:6531. Seed profile EZP:8076. Specialization EZP:8512. Section T EZP:8649–8729, with ADC Theorem A.1 at EZP:8729 |
| ADC Theorem A | ADC:386–414 | ATG Theorem 5.8 and the Nov 24 paper. Blocked families ADC:580. Plane and height lemmas ADC:751, 846. Bridge ADC:1920 |
| ADC transport theorem | ADC:13949–13974 | Hypotheses ADC:13800–13947. Proof ADC:13976–16535 |

Three structural facts about this graph.

* **No cycle.** The November 24 source at the pin (24 files, 5,585 lines) contains no reference to any December manuscript. ATG cites none of ADC, ABC, VOJ, EZP. ABC and VOJ cite each other, but VOJ states that it uses "the independently established arithmetic lemmas" of ABC and that "the effective abc conclusions in that paper use Theorem A and Appendix A here" (VOJ:366–368). I found no path from VOJ back through ABC Theorem A.
* **One bottleneck.** ABC and VOJ enter Family 382 only through ADC Theorem A.1(1)–(3). If that fails, abc, Vojta and everything downstream fail together.
* **The trust chain passes through a second extraordinary claim.** ADC imports two arguments from the paper "The matrix multiplication exponent is nine fourths": the mixed-product exponent argument (ADC:1573) and the multinomial diagonal argument for the direct-sum rule (ADC:1818). The headline of that paper is not used. The two arguments have to be checked in their own right. The Astra audit lists the same lines as cross-references needing provenance.

## 3. Family 382 (a): the product-formula tensor comparison

### 3.1 The statement that was refereed

ADC Theorem A (ADC:386–414) asserts a geometric functional $H$ on placed tensors over $K$ and, for each $\lambda>0$ and each place $v$, a translation-invariant Borel probability distribution on local functionals $P_v$. The two clauses that carry the comparison are quoted exactly (ADC:399–403, 407–413):

```latex
Its direct sum rule on $S$ is
$\operatorname{soft}_{W(S)+\lambda/2}$ at infinity and
$\operatorname{soft}_{W(S)}$ at finite places. In particular $D_S(q)$
has value $(W(S)+\lambda/2)\log q$ at infinity and $W(S)\log q$ elsewhere.
...
\item For every nonzero $T$ over $K$,
\[
 P_v(T)\le H(T)+\lambda\log F_v(T),\qquad
 \sum_v n_v\big(\mathbb E P_v(T)-H(T)\big)\ge0.
\]
\item If a $K$-linear operation $L$ gives a uniform increase in $H$ of at most $a$,
the uniform increase in $P_v$ is at most $a+\lambda\log\|L\|_v$.
```

Summing the local bound with the weights $n_v$ gives the two-sided form in the brief:

$$
0\ \le\ \sum_v n_v\big(\mathbb E P_v(T)-H(T)\big)\ \le\ \lambda\sum_v n_v\log F_v(T)=\lambda\,h_F(T).
$$

The other rules are: $H$ is invariant under nonzero scalars, additive on products, monotone under restriction, with direct-sum rule $\operatorname{soft}_{W(S)}$; each $P_v$ is additive on products, equals $\lambda\log|c|_v$ on a scalar $c$, and does not increase under maps of operator norm at most one (ADC:392–406).

### 3.2 What the rules force for matrices, and the proof in that case

**[theorem | independent_audit | class]** Put two legs at distance $w$. For a matrix of rank $r$, $H=w\log r$ (ADC:371–375). Let $w_v=w+\lambda/2$ at an infinite place and $w_v=w$ at a finite place. Additivity, the scalar rule, the direct-sum rule and invariance under norm-one changes of basis leave one candidate on a matrix with singular values (at infinity) or elementary divisors (at a finite place) $s_{v,1},\dots,s_{v,r}$:

$$
P_v=w_v\log\sum_{i=1}^r |s_{v,i}|_v^{\lambda/w_v}.
$$

* **Finite places.** $P_v$ depends only on the lattice spanned by the columns, so it is invariant under $\mathrm{GL}(\mathcal O_v)$ on both sides. At a place where the lattice is unimodular, $P_v=H$. Only finitely many places contribute. The local bound holds with $F_v=\max_i|s_{v,i}|_v$ because each summand is at most $F_v^{\lambda/w}$.
* **Infinite places.** $P_v$ depends only on the singular values, so it is unitarily invariant. With $\mu=\lambda/w_v\le2$ the power-mean inequality gives $\sum s_i^\mu\le r^{1-\mu/2}(\sum s_i^2)^{\mu/2}$, hence $P_v\le(w_v-\lambda/2)\log r+\lambda\log F_v=H+\lambda\log F_v$ with $F_v$ the Frobenius norm. Equality holds exactly when all singular values are equal.
* **Why $\lambda/2$ and only at infinity.** $r$ equal entries have Frobenius norm $\sqrt r$ and maximum norm 1. The increment $\lambda/2$ is the largest one compatible with the local bound. With increment $\lambda$ the bound fails (mutation 3 below).
* **Global bound.** For an integer matrix $M$ of rank $r$ with lattice index $I$ the sum over all places satisfies $\sum_v(P_v-H)\ge\frac\lambda2\log r+\frac\lambda r\log\big(\sqrt{\det MM^{\mathsf t}}/I\big)\ge0$. Dropping the infinite place makes it fail (mutation 6).

Scope. This is the order-two case over $\mathbb Q$, with a deterministic $P_v$. ADC assumes $K$ totally imaginary and needs distributions. The computation shows that the rules of Theorem A are consistent and sharp. It does not prove Theorem A for tensors of order at least three. That case rests on ATG Theorem 5.8 and the November 24 paper. The same two-point specialization is in the Astra audit §1.2 and in intake item OA-16. Mine is an independent derivation.

### 3.3 Decoys

| Decoy | Result in the model | Consequence |
|---|---|---|
| **D1**, tight frame with signed-column padding (`attacks/coach_reviews/review_03_gpt_20261212.md` L340–349): $I_d$ plus all $m=2^{d-1}$ columns $(1,\pm1,\dots,\pm1)$ | $RR^{\mathsf t}=(m+1)I$ and the lattice is $\mathbb Z^d$. Every finite gap is zero. At infinity $P_\infty=H+\lambda\log F_\infty$ exactly. The gap sum equals $\frac\lambda2\log d+\frac\lambda2\log(m+1)=\lambda h_F$. | The rules are saturated, not violated. The padding that makes the real lift of $e_1$ cost $1/(m+1)$ is charged in full through $F_\infty$. Any downstream use that drops the $F_\infty$ term is refuted by D1. |
| **Unimodular diagonal family** $\operatorname{diag}(p^a,p^{-a})$, integral form $\operatorname{diag}(1,p^{2a})$ | Gap sum $=\lambda h_F-2w\log2+o(1)$ as $a\to\infty$. | The budget $\lambda h_F$ is asymptotically attained. The upper bound has no slack either. |
| **Common scalar 32** (OA-19) | $H$ and the gap sum are unchanged, by scalar invariance and the product formula. The index of the image lattice of $\begin{pmatrix}1&0&3\\0&10&20\end{pmatrix}$ goes from 10 to 10240. | The comparison is projective. It does not see the integral index. An integrality claim needs separate bookkeeping. |
| **Omitted conjugates** (`0009cac`): $k\sqrt3-n\sqrt2=(\sqrt3-\sqrt2)^{2j+1}$, $3k^2-2n^2=1$ | The element is tiny at two embeddings and large at the other two. $\operatorname{size}$ (ATG:5834–5837) takes the maximum over all infinite places and stays at least the accuracy. | ATG Theorem 16.4 asks for a certificate at every embedding (ATG:5931–5956). The manuscripts do not omit conjugates. A version that measured one embedding only would be false (mutation 11). |
| **Reducible orders** (`0009cac`): $T_m=\{(x,y)\in\mathbb Z^2:x\equiv y\bmod m\}\subset\mathbb Q\times\mathbb Q$ | No element of $T_m$ lies in the product of the balls of radius $1/4$ around $1/2$ and radius $R$ around 0, for any $R$. | ATG Lemma 16.3 is stated for a number field. Its norm step fails for an order with zero divisors, since $(0,m)$ has norm zero. The lemma is correctly scoped. It does not extend to reducible orders. |
| **Function field** $\mathbb F_q[t]$, filters H2 and N1 | The local bound at every place, the product formula and the global inequality hold exactly on 60 random matrices over $\mathbb F_2[t]$ and $\mathbb F_3[t]$. Frobenius triples $t^p+(1-t)^p=1$ violate the Mason bound for $p=3,5,7$. | The matrix-level comparison is characteristic-free. By filter N1 it cannot be the carrier of abc. I did not test the filters N2 and N3. |

### 3.4 ATG Lemma 16.3

**[theorem | independent_audit | universal]** Statement (ATG:5859–5868): given at every place $v$ of a number field $K$ of degree $r$ a closed ball of radius $2^{r_v}$, with radii in the value group at finite places and $\mathcal O_{K_v}$ at almost all, the balls contain a common element of $K$ as soon as

```latex
\sum_v d_v r_v\ge \log\big(r|\disc K|^{1/r}\big)
```

with $d_v=[K_v:\mathbb Q_{v_0}]/r$ and the logarithm in base 2. I checked the proof (ATG:5869–5918) step by step. The Chinese remainder theorem reduces the finite conditions to a coset of an ideal $\mathfrak b$ with $N\mathfrak b=2^{-r\sum_{\rm fin}d_vr_v}$. In Minkowski coordinates the dual lattice is the conjugate image of $\mathfrak b^{-1}\mathfrak D^{-1}$. The bound $|N(x)|\ge(N\mathfrak b\,|\disc K|)^{-1}$ on nonzero elements and the AM–GM inequality give $\lambda_1(L^*)\ge\sqrt r\,2^{\sum d_vr_v}/|\disc K|^{1/r}\ge r^{3/2}$. Banaszczyk's transference theorem (ATG:5910) then bounds the covering radius by $r/(2\lambda_1(L^*))\le1$. Every step is correct. The norm step uses that $K$ is a field. For $\mathbb Q(\sqrt2)$ the hypothesis reads $\rho_1\rho_2\ge32$ for the two real radii, and the verifier finds a lattice point in every tested box at that product and none in a box of product $1/2$.

The lemma is elementary and unconditional. It is geometry of numbers, with no tensor input.

## 4. Family 382 (b): the Hodge-filtration comparison of ADC Section H.1

ADC numbers this subsection with the letter H followed by the digit one, with parts a, b and c. I write H.1, H.1a, H.1b, H.1c. It runs from ADC:13781 to ADC:13974. Its theorem is "Arithmetic transport" (ADC:13949–13974).

### 4.1 Every hypothesis, verbatim

The blocks below are exact source lines. The only omissions are the three sub-heading lines, the introductory paragraph ADC:13783–13798, the worked example ADC:13910–13925, and the equation tag line ADC:13939.

**H.1a, variations and generators (ADC:13802–13842).**

```latex
Let $k\to\infty$, put $r=\log k$, and take limits along the fixed
ultrafilter. Fix the range of Hodge indices for the grid. Let $b=b_k$
be an algebraic point of a fixed smooth quasi-projective base over a
number field. Write $h_b$ for its absolute logarithmic height in fixed
quasi-projective coordinates. We use a fixed finite list of polarized
integral variations of Hodge structure of weight zero and types in the
given range, called \emph{blocks}. All the families and level systems come from fixed data
over the base, with the corresponding conjugates at the
embeddings in use. We call these data the \emph{spread}.
The punctures, auxiliary
sections and arc centers below are fixed algebraic sections over
the base, after shrinking it if necessary. In particular their
finite coordinates at $b$ have height $O(1+h_b)$.
The following conditions specify the spread.

\begin{enumerate}
\item The variable of a block runs over a hyperbolic punctured line
relative to the base. We use an affine coordinate, with infinity among
the punctures and the other punctures given by disjoint sections.
There is an arithmetic $\mathbb Z_2$ local system on the spread with
Betti comparisons on the complex spreads in use. We only use its finite
dyadic levels. Constant Tate blocks of type $(0,0)$ with standard
lattices are allowed as well.
\item For each varying block fix an auxiliary section at a smooth
finite value of its argument. Along it we require compatible sections
of the arithmetic dyadic systems whose Betti realizations on the
charts of both packets are reductions of integral Hodge vectors.
The translates of these vectors under geometric monodromy at fixed
$b$ must span the rational fiber. We also require integral Hodge
covectors generating the dual by monodromy. The covectors need no arithmetic realization.
Here a Hodge vector or covector is of type $(0,0)$.
\end{enumerate}

At the packet embeddings the points $b$ stay in compact subsets of
finitely many smooth spread charts. We require the variations on the
complex spreads there, with local topological identifications of the
systems and the indicated sections of vectors and covectors.
Consequently we can choose the generating paths locally uniformly and
use Hodge frames ranging over compact sets on compact subsets of the
smooth locus. All these conditions are imposed on each packet. We
assume no comparison of de Rham realizations between the two packets.
```

**H.1b, arcs, wires and tests (ADC:13846–13908).**

```latex
We evaluate the variables on polynomial arcs. In the affine coordinate
each is a section, called the center, plus
\[
 u(t)=\sum_{j\ge1}u_jt^j .
\]
An ordinary center is a section disjoint from the punctures on
the spread after shrinking, and stays off them throughout the
compact charts. We also allow the center to be a finite
puncture, in which case $u_1=1$.

Take a number field of definition for the arithmetic data at
scale $k$, enlarging it as needed to include the arcs and the
tests below. At each place $v$ of this field assume simultaneous
bounds for all arcs
\[
 \log^+|u_j|_v\le j a_v,\qquad a_v\ge0,\qquad A=\sum_v n_v a_v ,
\]
with normalized weights as in Section~\ref{sec:A1}. At packet embeddings
we require a common bound $|u_j|\le C_0^j$ with $C_0$ fixed.
The radius of evaluation is $e^{-S}$, where
\[
 k^{7/10}\le S\le Ck
\]
for a fixed constant $C$.

Use a common interval of $O(r)$ consecutive binary digit positions and
let $N$ be two to the power of the number of positions in it. We call a digit
\emph{upper} if its position is at least zero and \emph{lower}
otherwise. Either set of digits may be empty. The complexified wires for
each block use two real copies of its lattice. Pull back the level-$N$
systems along the arcs to the generic point of the formal disk. Take the fiber over the field of Puiseux series with
algebraically closed coefficient field. We keep both
inertia, acting on roots of $t$, and the Galois action
on the coefficients.
At a complex embedding we identify the Puiseux fibers with
Betti fibers on a small sector and continue along the punctured disk.
We may append extra
\emph{cold} wires, free at level $N$ over $\mathbb Z/N\mathbb Z$ of
fixed rank, for which the Puiseux fibers and their actions suffice.

A test is a linear automorphism $g$ of the full wire module at level
$N$, commuting with inertia and transported with the data under field
embeddings. Thus, after a finite extension of constants if necessary,
it acts on the finite étale system over the generic point. We use a
bounded number of tests. Continuation through a full turn conjugates
the fiber description by inertia and leaves the experiments unchanged.

Labels belong to the dual module. In the dual coordinates of
Section~\ref{sec:G1}, including the minus sign for the imaginary
coordinate, the action on labels is $g^{-\mathsf t}$. To transport a
reading $E$, compose it with the inverse label action:
\[
 (gE)(\ell)=E(g^{\mathsf t}\ell).
\]
We use integral Betti coordinates from the fixed charts, with paths to
a puncture taken in sectors with bounded turns. Equivalently, for the
classical reading we may identify the fiber along the sector with one
in a nearby compact smooth patch. Two such choices differ on block
wires by bounded unimodular changes of basis. Each resulting upper-digit
reading determines the other with bounded ambiguity, by the carry
bound in fixed rank. This applies also to a change of sign on imaginary
coordinates. It is essential here to use integral markings, since a
general change of basis at level $N$ has no such bound.
```

**H.1c, displacement and conditional entropy (ADC:13929–13947).**

```latex
For each $k$ use a common number field for the coordinates of $b$,
the coefficients of the arcs and the other arithmetic data just
specified, including the finite systems and tests. Both the field
and the tests may vary with $k$. Give its complex embeddings uniform
probability. Let the
reference and comparison packets, denoted by $\mathrm{Ref}$ and
$\mathrm{Comp}$, each have probability at least $\delta=\delta_k>0$.
On extending the field we take all lifts of the packets. Require
\[
 1+\log k+h_b+A=o(\delta S).
\]

At an embedding with a choice of grid and of $t$ on the specified
circle, form a state $y$ by taking the canonical residue on the given
band of the field of Theorem~\ref{thm:VHS-field} for each block.
For a constant block use the same grid. Tensor
these states with the cold anchors on all extra wires. Use the signal
units of Section~\ref{sec:G10}.
```

**The theorem (ADC:13949–13974).**

```latex
\begin{theorem}[Arithmetic transport]\label{thm:transport}
Under the hypotheses of Sections~\ref{sec:H1a}--\ref{sec:H1c},
including \eqref{eq:H-height}, for each $k$ choose on each side
an embedding in the packet, thermal data as in
Section~\ref{sec:B10}, a grid as in Section~\ref{sec:G8} and
a phase of~$t$. The choices can be made so that Assertions~1
and~2 hold simultaneously for the whole list of tests.
Use signal units and limits along the prescribed ultrafilter.
\begin{enumerate}
\item For every test $g$, the squared displacement $d(y,gy)^2$
has the same limit on both sides.
\item On the reference side take jointly uniform labels on all wires.
Let $E$ read the digits at positions $\ge0$ on the block wires alone.
For each test its common limiting squared displacement is at least
\[
 2\lim\frac{H(gE\mid E)}{r},
 \tag{H2}\label{eq:H-entropy}
\]
where $H$ is Shannon entropy in natural units.
\item For \emph{every} embedding in either packet and every admissible
choice of thermal data, grid, band and phase, a block of $d_0$ real
wires with $u_k$ upper digits per wire has size
$\lim(d_0 u_k\log 2/r)$. Its limiting squared distances from both
anchors equal those of the step heating exactly the upper digits.
\end{enumerate}
\end{theorem}
```

### 4.2 The hypotheses as a list

Fixed once and for all:

* **F1** a smooth quasi-projective base over a number field, with quasi-projective coordinates (ADC:13803–13805);
* **F2** the range of Hodge indices (ADC:13803);
* **F3** a finite list of blocks: polarized integral variations of weight zero with types in the range (ADC:13806–13808);
* **F4** the spread: families and level systems from fixed data over the base, with conjugates (ADC:13808–13810);
* **F5** punctures, auxiliary sections and arc centers as fixed algebraic sections, so their coordinates at $b$ have height $O(1+h_b)$ (ADC:13811–13814);
* **F6** each block lives on a hyperbolic punctured line relative to the base, infinity among the punctures, the others disjoint sections, with an arithmetic $\mathbb Z_2$ local system and Betti comparisons, used only at finite dyadic levels; constant Tate blocks of type $(0,0)$ allowed (ADC:13818–13824);
* **F7** for each varying block an auxiliary section at a smooth finite value, with compatible sections of the dyadic systems whose Betti realizations on the charts of both packets are reductions of integral Hodge vectors; their monodromy translates at fixed $b$ span the rational fiber; integral Hodge covectors generate the dual by monodromy (ADC:13825–13832);
* **F8** the constants $C_0$ and $C$, the rank of the cold wires, and a bound on the number of tests (ADC:13864, 13869, 13882–13884, 13889–13890).

Moving with $k$:

* **M1** the point $b=b_k$ and its height $h_b$ (ADC:13803–13805);
* **M2** the number field, enlarged to contain the arcs and tests; "Both the field and the tests may vary with $k$" (ADC:13856–13858, 13929–13932);
* **M3** the arcs $u(t)=\sum_{j\ge1}u_jt^j$ with $\log^+|u_j|_v\le ja_v$ and $A=\sum_vn_va_v$, and $|u_j|\le C_0^j$ at packet embeddings; a center is an ordinary section off the punctures or a finite puncture with $u_1=1$ (ADC:13846–13865);
* **M4** the radius $e^{-S}$ with $k^{7/10}\le S\le Ck$ (ADC:13866–13869);
* **M5** a common interval of $O(r)$ binary digit positions, $r=\log k$ (ADC:13871–13872);
* **M6** the tests: automorphisms of the level-$N$ wire module commuting with inertia and transported under field embeddings (ADC:13886–13889), read in integral markings (ADC:13899–13908);
* **M7** the two packets, each of probability at least $\delta=\delta_k>0$ among the complex embeddings, with all lifts on extending the field (ADC:13932–13936).

Linking fixed and moving data:

* **L1** compactness: "At the packet embeddings the points $b$ stay in compact subsets of finitely many smooth spread charts" (ADC:13835–13836);
* **L2** the growth condition $1+\log k+h_b+A=o(\delta S)$ (ADC:13938);
* **L3** "We assume no comparison of de Rham realizations between the two packets" (ADC:13841–13842). This is the absence of a hypothesis. It is what makes the theorem non-trivial.

### 4.3 Does the ultralimit lose uniformity over moving bases and fields?

**[implication | unchecked | class]** This is an analysis of the statement. I did not referee the proof (ADC:13976–16535).

1. The base and the spread do not move. Only the point $b_k$ moves on a fixed base. Uniformity over $b_k$ is bought by L1 and nothing else. At the packet embeddings the Hodge frames range over compact sets, and the text says so: "Consequently we can choose the generating paths locally uniformly" (ADC:13839–13841). Without L1 the frames can degenerate and the statement gives nothing. A base that itself varies with $k$ is outside the theorem.
2. The field moves freely, and the tests with it. The only control is L2 together with the mass bound M7. A packet may shrink, but not faster than $(1+\log k+h_b+A)/S$. A bounded ratio is not enough: the Astra audit gives the control $k=t^{10}$, $S=t^8$, $\delta=1/t$, height $t^7$, where the ratio stays constant.
3. The conclusions are equalities and inequalities between limits along one fixed ultrafilter (ADC:240, 13802, 13956), in signal units. They carry no rate. The choices of embedding, thermal data, grid and phase are made for each $k$ and for the whole bounded list of tests at once. Nothing is asserted for a list of tests that grows with $k$.
4. So the statement itself is uniform exactly as far as its hypotheses say: fixed base, compact position at the packets, bounded test list, growth condition. It is not uniform in a quantitative sense. Any effective statement downstream has to come from somewhere else. In VOJ and EZP it comes from proof search over a compactness argument (VOJ:804, EZP:494–497, 2310–2348), with no running-time bound (VOJ:287, EZP:2376–2377).
5. EZP states the cost of that device. The search needs the bound in every countably saturated model of a fixed finite theory, "without assuming elementary equivalence to the intended universe" (EZP:2284–2289). There "an asymptotic assertion interpreted in the model might hold only beyond a nonstandard threshold" (EZP:6837–6838), and "merely importing an asymptotic theorem without its rate would not justify that step" (EZP:2396–2397). The transport theorem is a statement about limits along an ultrafilter with no rate. So it cannot be used as stated for the computable bound, and EZP does not use it. It replaces the grid input by a lemma with standard constants (EZP:6842–6859). The proof of that lemma is a checklist over ADC Sections D to H: "We use the constructions of [T02, Sections D–H]. Their fixed-$k$ results apply internally" (EZP:6862–6863), followed by itemized reasons why each constant stays standard (EZP:6885–7231). I read about half of the checklist (EZP:6861–7010, 7196–7231). Each item gives a reason in a few sentences and refers back to ADC for the estimate. None is a self-contained derivation. This is the place in Family 383 where an ultralimit could lose uniformity, and verifying it means re-reading ADC Sections D to H for rates. The Astra audit of the twelve manuscripts names the same gate (uniformity at EZP:6351–6576, 6842–7230, 10637–10670). What is added here is the manuscript's own sentence that the asymptotic theorem cannot be imported, and the form of the replacement.

The Astra audit of the proof (`astra63_w20_hodge_h1_and_3exports_audit.md`, §1.2–1.3, landed in `d8d3805`) reports that the deduction survives line by line relative to its stated inputs. I cite it and did not check it.

### 4.4 Does every downstream call in Family 383 satisfy every hypothesis?

**[theorem | independent_audit | instance]** No call does, because no manuscript of Family 383 calls the theorem. The search covered every reference style: citations with an argument, macro references and plain text.

* **ABC** does not cite Section H at all. Its five citations of ADC are at ABC:595, 3498, 3538, 3544, 3602, all into Section A (Theorem A.1, Sections A1 and A9, Lemma A.6).
* **VOJ** cites ADC on four lines (VOJ:653, 1485, 2161, 2209). Three of them name "Theorem A.1(1)–(3)" and none names Section H.
* **EZP** cites ADC on 124 lines, 25 of them into Section H. None cites the transport theorem. One names its subsection: "For an arithmetic application of this choice see [T02, Section H1c]" (EZP:6613), about a choice of thermal data. Thirteen cite the later subsections two to six of Section H (EZP:7157, 8112, 8120, 8124, 8151, 8714, 9062, 9195, 9612, 9651, 9686, 9720, 9773). Eleven cite numbered statements that come after the theorem: Lemmas H.2, H.3, H.6, H.8, H.9, H.13, Proposition H.10 and three displayed equations (EZP:8086, 8114, 8160, 8176, 8847, 8923, 9177, 9343, 9771, 9805, 10143). EZP then states its own availability theorem (EZP:6531–6570) and proves the transport it needs in Section T: "We follow the method of [T03, Sections 10–14]. Two changes are essential. The seeds can approach their boundary at widely different rates under different embeddings, and a single test may use an arbitrarily long list of seeds." (EZP:8660–8663).
* **EZP re-proves the third assertion as well.** Its lemma on the seed profile (EZP:8076–8083) is the profile statement of assertion (3) for a moving bridge. The proof begins "We use the proof of [T02, Proposition H.10]. There are two points to check. The generating paths may use several shuttles, and the other punctures of our bridge can move." (EZP:8086–8088) and ends "The argument requires no uniform compactness of the bridge parameters." (EZP:8181–8182). For the first assertion EZP adapts the specialization theorem of the Monodromy paper (EZP:8442–8444, 8512).

Hypothesis by hypothesis, ADC H.1 against the availability theorem of EZP:

| ADC H.1 | EZP | Status |
|---|---|---|
| F3: a fixed finite list of blocks (ADC:13806) | A fixed finite collection of templates, but "an internally finite list of calls" (EZP:6540), and each block is a direct sum of $O(N)$ calls with repetitions | **Weakened.** The list grows with $k$ |
| L1: $b$ stays in compact subsets of finitely many charts at the packet embeddings (ADC:13835) | No such condition. Seeds approach the boundary at different rates under different embeddings (EZP:8661). Depth is bounded by $k^\gamma$ (EZP:6562–6563) | **Dropped** |
| L2: $1+\log k+h_b+A=o(\delta S)$ (ADC:13938) | $1+\log k+\sum_{\text{distinct calls}}(1+\log k+h(x))\le\delta k^\alpha$ (EZP:6549) | **Replaced** by a summed condition. Per call it implies L2 since $\alpha<\beta$ |
| M4: radius $e^{-S}$, $k^{7/10}\le S\le Ck$ (ADC:13867) | $t=\exp(-k^\beta)$ with $\beta$ in an interval inside $(\max\{7/10,(1+\alpha)/2\},1)$ (EZP:6535–6538, 6590) | Inside the window |
| M7: two packets of mass at least $\delta$, all lifts (ADC:13932–13936) | A bounded number of nonempty packets, $\delta$ the least mass, all lifts (EZP:6540–6546) | Generalized |
| F8: a bounded number of tests (ADC:13890) | Boundedly many tests, each on anchors and boundedly many blocks | Same |
| Limits along a fixed ultrafilter (ADC:13802) | Internal $k$ in an ultrapower, standard parts (EZP:2244) | Same device |
| Conclusion: equal limiting squared displacement, with an entropy lower bound | "For each prescribed test the output size is the same at all selected embeddings" | A different conclusion |

EZP says this itself: "This extends the comparison of [T03, Section 5.3] to growing lists" (EZP:6572–6576). The two changes are exactly the two places where uniformity could leak: a moving point that leaves every compact set, and an unbounded family of tests. EZP handles them by a new argument (a tensor product of frames before the Taylor jet), not by H.1. That argument is unaudited.

**The Monodromy paper.** MON is outside the five manuscripts. EZP cites it on 98 lines, by my reading almost always as a method ("we adapt", "following", "as in", "the argument of"). MON names the transport theorem on seven lines. Three are black-box uses of the third assertion, each for the standard profile of a seed on a straight cusp arc with $S=Ck$ and zero arc height, so that L2 reads $1+\log k+h_b=o(\delta Ck)$ (MON:2541–2545, 4997–5000, 5865–5866). Two describe assertions (1) and (2) as the model for MON's own specialization theorem (MON:2576–2580, 6387–6390), which replaces them. I did not check the three calls against F1–F8, M1–M7 and L1. They are where the Astra audit of the deduction applies.

Consequence for planning. Certifying the transport theorem as stated discharges no call in Family 383, because there is none. It bears on three calls in the Monodromy paper. What EZP takes from ADC Section H is proof technology: the estimates of Sections H2 to H6 and the proof of Proposition H.10, re-run without L1, for growing lists, and with standard constants in every model. The ledger sentence that Zilber–Pink "requires H.1" (errata row `astra_oai_382_384`) is right about the machinery and wrong about the statement. The load of EZP sits in its own Sections L2 (EZP:6832–7231), L6 (EZP:8027–8270) and T (EZP:8649 onward).

## 5. Family 383: the hostile questions

### 5.1 abc: where the exponentials live, and whether `tower 3 (12n+90)` is reachable

**[theorem | independent_audit | universal]** Take $\epsilon=1/(n+1)$. Write $T_j$ for $j$ iterated exponentials in base 2.

| Source | Bound on $c$ outside $c\le\operatorname{rad}(abc)^{1+\epsilon}$ | Levels |
|---|---|---|
| Archive `AbcInequalityRationals.lean:40` | multiplier $T_3(12n+90)$ | 3, slope 12 |
| Lean `OAI/NumberTheory/ABC/Effective/Statement.lean` | $3^{H_*}$, $H_*=2^{k^3}$, $k=2^{s^{50}}$, $s=2^{\lceil64000/\eta\rceil}$, $\eta=\epsilon/(1+2\epsilon)=1/(n+3)$ | 4, slope $3.2\cdot10^6$ |
| TeX, ABC Theorem A through VOJ Appendix A | $\mathrm{tow}_6(10^{15}(n+2))$ | 6 |

The Lean multiplier satisfies $\log_2\log_2\log_2 3^{H_*}=3s^{50}+o(1)$ with $s^{50}=2^{3.2\cdot10^6(n+3)}$. The archive needs this to be at most $12n+90$:

$$
3^{H_*}\le T_3(12n+90)\iff s^{50}\le 4n+30\ \text{(up to rounding)}.
$$

With $s=2^{64000(n+3)}$ this fails for every $n$. It fails even for the shortest non-trivial length $s=2$ unless $n\ge(2^{50}-30)/4\approx2.8\cdot10^{14}$.

Each exponential has a structural source in the written argument.

| Level | Lean | TeX (ABC appendix) | Why it is there |
|---|---|---|---|
| 1 | $s=2^{\lceil64000/\eta\rceil}$ | $s=2^{\lceil10^9/\eta\rceil}$ (ABC:6679) | The Witt count controls a fourth moment with $\Delta_m=4/h_m$, $h_m$ the harmonic number (ABC:1087–1090). One needs $4/h_{s-1}\le10^{-5}\epsilon$ (ABC:6695–6696). Since $h_m\sim\log m$, $\log s$ is of order $1/\epsilon$ |
| 2 | $k=2^{s^{50}}$ | $k=2^{s^{120}}$ | Transport heights carry a factor $C_s\exp(L/32)$ with mask scale $L\le s^{116}$ (ABC:6726–6729, 6784–6794) |
| 3 | height threshold $2^{k^3}$ | $\log A_0\le k^3$ (ABC:6797–6798), list thresholds $2^{4k^9}$ | The number of patterns in the list |
| 4 | $c\le3^{H_*}$ | $c=e^H$ | From height to size |

The released TeX reaches an explicit bound on $c$ only through VOJ Appendix A, which spends two more levels: $s=2^{10^{10}N}$, $B=2^{2^{s^4}}$, $K=2^{B^5}$, $H>2^{X^3}$ with $X=K^{20}B$ (VOJ:7888–7941). ABC's own direct argument "gives no upper bound" (ABC:4960), and its count of exceptional ranges is $\exp\exp\exp(C/\eta)$ (ABC:257–262).

**Answer to the steer.** The proof as written cannot be tightened to $T_3(12n+90)$ by choosing constants. Levels 2 to 4 would already use up the three levels of the archive, and then only if $s^{50}$ were linear in $n$ with slope at most 4. The extra exponential is level 1, the Witt length. Removing it needs a concentration bound that decays polynomially in the length instead of like $1/\log m$. Even then the result would be $T_3$ of a polynomial of degree at least 50 in $n$. This is a statement about this proof. It is not a lower bound for abc. Two Astra reports reach the same conclusion from the Lean parameter records and go further. `astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md` §1.9 (landed in `c920367`) gives an exact parameter floor and a four-level upper bound $T_4(1800009N)$. `astra63_w20_lane4_r10_abc_tower3_single_target_and_n_primitives_audit.md` (landed in `a40cb1c`) finds a second exponential charge in the folded transport, independent of the price argument, and a sharp positive threshold for $\epsilon\ln s$ in the unweighted moment grid. The necessity $3s^{50}<12n+90$ is already in the Wave 21 replan specifications. The last R10 item bears on level 1: within the printed count no choice of constants makes the Witt length sub-exponential in $1/\epsilon$, so the bound I ask for above would have to come from a different count. My table was derived from the TeX before I read these reports. It is a coarser independent reading, and its addition is the TeX line references.

### 5.2 abc: gaps and cheats looked for

| Suspicion | Finding | Depth |
|---|---|---|
| Circular height bound in Theorem A | None found. Theorem A is proved by citation of VOJ (ABC:4988, 5039). VOJ uses the lemmas of ABC, not its Theorem A (VOJ:366–368) | Citation graph, complete |
| The direct proof is ineffective | Confirmed, and stated by the authors: "Neither the choice of the distinguished label nor the approximation of the values over residue fields needs to be effective" (ABC:6837–6838). Effectivity of abc therefore rests entirely on VOJ Theorem A (compactness and search) and Appendix A | Reading |
| Ramification, wild primes, $p=2$ | In the three-marks reduction every prime dividing $abc$ counts once, including 2: "Each $w$ counts at most once, even at a crossing" (VOJ:239). For rational points $d(F)=0$. For bounded-degree points the loss is bounded by the relative different (VOJ:320–345). No miscount found. The Witt count uses auxiliary large primes ("we let $p$ tend to infinity", ABC:6836–6837), so wildness at 2 does not enter there | Reading. The Witt count itself (ABC:1039–1100) is unaudited |
| Ultrafilter on an unbounded family | The direct proof starts from a sequence with $H-(1+\epsilon)R\to\infty$ (ABC:410–412) and uses limits along a fixed ultrafilter (ADC:240). The conclusion is qualitative. I found no misuse and did not audit the limit arguments | Reading |
| Split family $(256,\,r^{32}-256,\,r^{32})$ | Compatible with the theorem, which has a cutoff. With constant one it fails at $r=67121$, see §7 | Exact |
| Brox IR30, $A^3+B^3=3^nC$ | Not tested here | None |
| Szpiro and Frey | Szpiro follows from abc classically. The archive constants fail (rows 33, 34 of §9) | Matrix |

### 5.3 Vojta: bounded degree, moving divisors, normal crossings, and the constant $-60$

* **Bounded degree.** Theorem A holds for $[F:K]\le r$, and "the exceptional set and constant may depend on all the fixed data, including $r$ and $\epsilon$" (VOJ:263, 286–287). A single exceptional set for all degrees is not claimed. The archive asks for that in `VojtaBothDegrees`.
* **Moving divisors.** $D$ is fixed in Theorem A. Moving forms occur only in ABC Theorem B, which has a linear dependence on $h(F)$ and no effective constant (ABC:188–197, 372).
* **Normal crossings.** $D$ must have geometric normal crossings, understood étale locally (VOJ:255, 268). "We assume the asserted geometric properties of the data. The algorithm need not decide them." (VOJ:283–284). The theorem is a promise statement. On a wrong promise nothing is asserted.
* **The exceptional set may absorb the hard part.** "The algorithm may include the complement of the chart in $Z$" (VOJ:278–279). This is how the theorem avoids gluing over a fixed base, which fails by OA-09.

**The degree-154 form and the prescribed constant.** The form is $\Phi=XY^{153}P((X/Y)^4)$ with $P\in\mathbb Z[t]$ of degree 38. I rebuilt $P$ from the factors recorded in intake OA-37 and confirmed: content 1, $P(0)=2^{22}$, leading coefficient $-32768$, $\|P\|_1=836239477423071446<2^{60}$, and $\gcd(P,P')=1$ modulo 13 with the degree retained. So $\Phi=XY\cdot Q$ with $Q$ a squarefree form of degree 152 prime to $XY$, the divisor $D$ is reduced of degree 154, and $K+D\simeq\mathcal O(152)$. The promise of normal crossings holds.

The clause "one may prescribe any integer in place of $C$" (VOJ:264–265) is sound in logic. Apply the theorem with tolerance $\epsilon/2$ and move every point with $\frac\epsilon2h_A(x)<C_0-C$ into $Z$. By Northcott these are finitely many points of bounded degree, and a finite set is a proper closed subset because $\dim X>0$. So the clause costs nothing in the proof and its price is paid in the size of $Z$. Here is the price.

**[implication | independent_audit | instance]** Suppose VOJ Theorem A holds for $(\mathbb P^1,D)$ with $A=\mathcal O(1)$, degree bound 1, $\epsilon=1/16$, prescribed constant $C=-60$, no excluded places, and the standard presentations: $h_{K+D}=152\,h$ and the contact test given by the primitive form $\Phi$. Then $Z$ contains every integer point $[r:1]$ with

$$
2\le|r|\le 188372349111934275660\approx1.88\cdot10^{20}.
$$

Proof. For such a point outside $Z$ the theorem asserts $152\log|r|\le N^{(1)}+\frac1{16}\log|r|-60$, and $N^{(1)}=\log\operatorname{rad}J(r)\le\log|J(r)|$ with $J(r)=rP(r^4)$. This fails as soon as $|J(r)|^{16}<|r|^{2431}e^{960}$. Since $|P(t)|\le\|P\|_1t^{38}$ for $t\ge1$, it fails for $2\le|r|\le45372106$. Since $|P(t)|\le32769\,t^{38}$ for $t\ge\|P\|_1$, it fails for $10^5\le|r|\le188372349111934275660$. The two ranges overlap. Points with $J(r)=0$ lie on $D\subset Z$. The verifier does this in exact integer arithmetic and checks 12 sample points directly, including the endpoint. At twice the endpoint the sufficient condition no longer holds, so the figure is not an artefact of the estimate.

Consequences.

1. $Z$ has at least $3.7\cdot10^{20}$ rational points. In the chart $Y=1$ the Lean output is a patch index and one polynomial given as a list of monomials (`Cut := ℕ × Poly`, `Poly := List (List ℕ × Coeff)`, `EffectiveVojta/Problem.lean:33`, `PolynomialCodes.lean:35`). A real polynomial with $m$ nonzero terms has at most $m-1$ positive roots (Descartes). So every valid output has at least $1.88\cdot10^{20}$ monomials. The solver exists as a partial recursive function and its output on this instance cannot be written down.
2. The weaker inequality that the split-family lane wants, $\Delta(J(r))<\frac{17}{16}\log r$, follows outside $Z$ because $\log\|P\|_1-60<0$. Inside the forced range it has to be checked directly. It is false at $r=3$: $16\mid80$ and $80\mid P(81)$, so $\Delta\ge\log8>\frac{17}{16}\log3$.
3. The constant $-60$ is not forced. Any integer $C\le-42$ makes the additive term negative ($\log\|P\|_1\approx41.27$). Each unit of $C$ moves the floor by the factor $e^{16/17}$. With $C=-42$ the floor is $8270993805977\approx8.3\cdot10^{12}$.
4. With an unprescribed constant (`solve_correct`) the output need not be large, but then $C>0$ is unknown and no cutoff follows.

This answers the open item of the intake ("Bound the height of the exceptional polynomial", `openai.md` L72) from below, and the request of the Astra audit to challenge the fixed-form realization at VOJ:253–284. The realization is valid. It is useless for an explicit cutoff.

### 5.4 Effective Zilber–Pink: mixed Shimura varieties and the archive

EZP Theorem 1.1 (EZP:230–238) fixes a complex mixed Shimura variety $S$ with a projective embedding and gives a recursive $F_S$ with $\sum_{Z\in\mathrm{Opt}(Y)}\deg Z\le F_S(d)$. Theorem 1.2 (EZP:240–246) lists all optima of a constructible $X$ over $\overline{\mathbb Q}$ at congruence level. The Lean comparator names match: `computable_degree_bound` and `computable_optimal_listing`. The setting is genuinely mixed. Against the archive:

| Archive clause | What EZP gives | Gap |
|---|---|---|
| `ZilberPinkConjecture.lean:269`, pure bound `ack 22 (δ + s + 1)`; `:306`, mixed bound `ack 26 (δ + s + 1)` | A recursive function, by search: "The search proves existence of a Turing machine. It gives no bound on its running time." (EZP:494–497, 2376–2377) | Constants: computable is not Ackermann-bounded |
| The same clauses quantify over every `LieLattice n` or `Datum n` of size at most $s$ | One fixed $S$ with a fixed embedding | Uniformity in the Shimura datum |
| `ZilberPinkHeights.lean:250`, `ack 20 (s + 9)`; `:383`, `ack 26 (s + 1)`; `:385–387`, models, congruence subgroups and integer equations of bounded height | Degrees of optima | Heights and integral models. The Carbon audit has a counterexample: on $Y(1)^3$ the optimal height is unbounded at fixed degree |
| Intrinsic period domains | An embedded variety and a complex immersion | Dictionary |

The port `attacks/lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean` (1,953 lines, no `sorry`) supplies pieces of that dictionary on the pure side: period points, Hermitian domains and frames. It does not supply heights or Ackermann bounds, and EZP supplies neither. Rows 40 and 41 stay open on constants and on hypotheses even if EZP is valid.

## 6. The Lean development at the pin (static inspection, no build)

Everything here was read from Git objects with `git cat-file`. Nothing was compiled and the kernel was not run.

| Solution module | Files in import closure | Lines | Markers `sorry`, `axiom`, `native_decide`, `ofReduceBool`, `implemented_by`, `extern`, `unsafe`, `addDecl`, tactic `admit` | Outside imports |
|---|---|---|---|---|
| `OAI.NumberTheory.ABC.Main` | 507 | 104,499 | 0 | Mathlib, Lean |
| `OAI.NumberTheory.ABC.Effective.Main` | 569 | 117,320 | 0 | Mathlib, Lean |
| `OAI.NumberTheory.Vojta.Main` | 1,266 | 292,878 | 0 | Mathlib, Lean |
| `OAI.NumberTheory.EffectiveVojta.SolverTheorems` | 1,328 | 297,940 | 0 | Mathlib, Lean |
| `OAI.AlgebraicGeometry.ZilberPink.EffectiveTheorems` | 13,808 | 2,607,453 | 0 | Mathlib, Lean |

* Seven comparator configurations (`ClassicalABC`, `EffectiveABC`, `SharpHigherABC`, `TruncatedVojta`, `EffectiveVojta`, `UnboundedVojta`, `EffectiveZilberPink`) permit exactly `propext`, `Quot.sound`, `Classical.choice`.
* **Definition alignment for abc.** The five constant fragments (`eta`, `wittLength`, `digitCount`, `heightThreshold`, `cutoff`) are identical in the challenge file and in `Effective/Statement.lean`. The hypotheses of `LogRadicalBound` are: $0<\eta<1/2$, positive naturals, $a+b=c$, coprime, `heightThreshold η ≤ log c`. No hidden hypothesis. Against `AbcInequalityRationals.lean` the shape agrees and the constant does not (§5.1).
* **The source of the Lean abc theorem is not in the release.** The docstring reads "The constants are those of Theorem A of OpenAI, *Effective abc and exceptional hypersurfaces for higher sums*" (`Effective/Statement.lean` L10–11, also `Effective/Main.lean:14`). None of the 779 directories under `preprints/` carries that title. The only abc directory is the December 11 one. The Lean cutoff has four levels and ABC Theorem A has six, so the Lean theorem implies the TeX theorem and not conversely. A referee of the TeX has therefore not refereed what the Lean claims to check.
* **Vojta.** `solve_correct` gives a partial recursive solver with some $C>0$. `prescribed_correct` gives one for every integer $C$ under `0 < topologicalKrullDim P.X` (`SolverTheorems.lean` L375–397). Both match VOJ Theorem A, including the promise form: `Problem` carries normal crossings and bigness as fields.
* **Two elaboration-level oddities.** `SolverTheorems.lean:48` runs `run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}`, which clears an environment extension inside a theorem module. The closures also define custom tactic elaborators (`agree_dict`, `explicit_rfl`). Neither can make the kernel accept a false proof. Both are reasons to trust only a replay of the compiled declarations.
* There are 2 `opaque` constants in the abc closures (`ABC/Witt/Vec.lean:45`, `Transcendence/Tensor/Diagonal/BoundCore.lean:37`) and 12 in the Zilber–Pink closure. They are subtype-valued witnesses and need an inhabitant, so they add no axiom.

What this does not show: that the files compile, that the compiled theorems are the stated ones, or which axioms the kernel reports. The Astra audit (§2.6 there) made the same scan over all 16,035 files. My closure digests and the last three observations are additions.

## 7. The four negative controls of the steer

| Control | Status here |
|---|---|
| (a) OA-05: $r=67121$ refutes the split bound with constant one | **Confirmed and sharpened, exact.** $q=463297$ is prime, $q^2\,\|\,r^{16}+16$, the local weight $7k/8-1+\gcd(8,k)/8$ equals 1 at $k=2$, and $q^{128}>(r^{16}+16)^9$. In addition the triple $(256,\,r^{32}-256,\,r^{32})$ itself violates abc with constant one at exponent $1+1/511$: $r^{32\cdot511}>(2r(r^{32}-256)/q)^{512}$. So the premise $R\ge\frac{511}{512}\,32\log r$ of the split-family implication fails at this $r$, not only its conclusion |
| (b) OA-09: avoidance of the boundary at every valuation does not glue over a fixed base (blow-up at $(2,2)$) | Not re-derived. Cited from the intake and from the Carbon audit. Relevant to VOJ only through the remark of §5.3 that $Z$ may contain the complement of a chart |
| (c) OA-19: the projective gap does not determine the integral index | **Confirmed** on a three-column example: the scalar 32 leaves the gap sum unchanged and moves the index from 10 to 10240 (§3.3) |
| (d) Lean cutoff with four exponentials against `tower 3 (12n+90)` | **Answered** in §5.1. Lemma 16.3 is in §3.4, the degree-154 form in §5.3 |

## 8. Stress tests run on AWS

Verifier: `attacks/checks/fable52_bedrock_w20_openai_math_382_383_check.py` (Python 3.12.3, standard library only, exact integers and rationals, `Decimal` at 60 digits where logarithms are needed, floating point only in the 113 rows for V2). Run in `/home/ubuntu/w20_fable_openai_382_383_audit` against the staged repository and a copy of the archive. Result: **3,759 of 3,759 checks pass, 40 of 40 planted mutations are detected, no stage skipped, exit 0**, in 49 s.

| Stage | Content | Rows |
|---|---|---|
| A | Custody: 5 digests, 5 line counts, 93 quoted anchors at their exact lines. Citation graph: 14 cross-manuscript counts, abc and Vojta cite ADC only in Section A, the 25 lines of EZP citing Section H with no citation of its theorem, no reference to the theorem in any style in ABC, VOJ or EZP. Context manuscript MON: digest, line count, 9 anchors, the 7 lines naming the transport theorem, the 3 black-box uses of its third assertion | 139 |
| B | Two-point model on 44 integer matrices and 5 parameter pairs: local bound at every place, global lower bound, closed lower bound. D1 frames are tight and saturate. Diagonal family: deficit within the exact error term of $2w\log2$. Operation rule. Scalar 32 with index 10 to 10240 | 895 |
| C | The same comparison over $\mathbb F_2[t]$ and $\mathbb F_3[t]$ in exact arithmetic on 60 matrices. Frobenius triples for $p=3,5,7$ | 295 |
| D | Pell units to 40 digits and their size. Lemma 16.3 over $\mathbb Q$ for all moduli up to 30, over $\mathbb Q(\sqrt2)$ at radius product 32. The reducible order | 531 |
| E | Interface arithmetic of the price menu. Tower chain of VOJ Appendix A. Lean constants against `tower 3 (12n+90)` for $n<30$ and two large $n$, with the budget $s^{50}\le4n+30$ | 488 |
| F | Split family $r=3,\dots,13$: factorization identity, coprimality, radical. The witness $r=67121$, $q=463297$, and the violation at exponent $1+1/511$ | 31 |
| P | The degree-154 form: the three polynomial identities, degree, content, norm, squarefreeness modulo 13. Forced range for $C=-60$ and $C=-42$, 16 sample points | 33 |
| T | Bridge arithmetic for §10. The Witt exponent $w$ for $n<40$ and two large $n$. The bracket $T_4(50w+1)<\mathrm{cutoff}<T_4(50w+2)$. Row 02 and the cap of its shell below the cutoff. The degree-one slices of rows 01 and 03. The tolerance theorem at its largest admissible tolerance for the same $n$: bin, bracket, comparison with the cutoff, and its supremum against row 02 and the degree-one slices. The slope-two thresholds $j_0$ (cutoff) and $j_1$ (tolerance theorem). 60 sampled rationals for the dictionary from $x$ to a triple. Ramification charge against the discriminant in 51 quadratic fields. The other exponents at a deciding index for 12 sample indices up to $2^{9600010}$, with the first index $2^{6400048}-8$ at which any instance applies. The two inequalities behind V2 on a grid, in floating point | 1,191 |
| G | Lean: five import closures by file count and digest, no hard marker, imports only Mathlib and Lean. Seven comparator axiom lists. Constant fragments. Cited title absent from the release. The `Cut` and `Poly` encodings and the Zilber–Pink theorem names. The November paper has 24 TeX files and no reference to a December manuscript. Scanner self-test | 43 |
| H | Archive: digest, 41 files, 7,424 lines, one `theorem statement : Statement := sorry` per file, 19 quoted constants and 41 deciding lines at their exact lines, class tally | 113 |

Mutation outcomes. Each mutation changes one input or one claim and must make at least one row fail. All 40 did.

| # | Mutation | # | Mutation |
|---|---|---|---|
| 1 | custody digest altered | 16 | menu identity with constant 10 |
| 2 | custody anchor shifted by one line | 17 | tower chain with first exponent $4\cdot10^{10}$ |
| 3 | archimedean increment $\lambda$ in place of $\lambda/2$ | 18 | Witt length replaced by 1 |
| 4 | tight frame with one sign flipped | 19 | split family with even $r$ |
| 5 | frame saturation with the wrong increment | 20 | split factor $r^8+2$ |
| 6 | infinite place omitted from the product inequality | 21 | $\epsilon=1/510$ |
| 7 | operation bound without the norm term | 22 | witness prime shifted by two |
| 8 | index claimed invariant under the scalar 32 | 23 | local weight without the gcd term |
| 9 | function field: wrong sign of the degree valuation | 24 | marked form with the factor $t-2$ counted twice |
| 10 | Mason bound claimed for a Frobenius triple | 25 | prescribed constant 0 in place of $-60$ |
| 11 | size computed at one embedding only | 26 | one archive row booked as implied |
| 12 | Pell recurrence altered | 27 | planted `sorry` in Lean source |
| 13 | covering over $\mathbb Q$ with radius $M/8$ | 28 | planted `axiom` in Lean source |
| 14 | covering over $\mathbb Q(\sqrt2)$ below the covolume | 29 | archive anchor on the wrong line |
| 15 | covering claimed for the reducible order | 30 | planted citation of the transport theorem |
| 31 | planted macro reference to the transport theorem | 32 | one more black-box call claimed for the Monodromy paper |
| 33 | cutoff claimed below $T_4(50w+1)$ | 35 | slope-two threshold one index too early |
| 34 | fixed-degree constant at degree one claimed to follow from the cutoff | 36 | radical dictionary without the $x-1$ condition |
| 37 | height threshold claimed to be $T_2(3/\eta)$ | 38 | unbounded-degree clause claimed from one fixed exponent $u$ |
| 39 | cutoff claimed to be the least multiplier the tolerance theorem gives | 40 | slope-two threshold of the tolerance theorem one index too early |

Limits. These are finite tests of consequences and of the matrix case. They are not tests of ADC Theorem A for tensors of order three or more, of the transport theorem, or of any headline theorem of Family 383. Stage G is a source scan, not a kernel check. Stage T checks the arithmetic of the bridges. It does not check the imports.

## 9. Archive compatibility matrix: Families 382 + 383 against the 41 unmodified statements

Each archive file is one conjunction `theorem statement : Statement := sorry`. The row gives one deciding line. Classes:

* **IMPLIED** every conjunct follows from stated theorems of the five manuscripts with the printed constants. **No row.**
* **CONST** a theorem of the same shape exists, and the first failing clause is a printed constant.
* **HYP** before any constant is compared, the clause needs hypotheses, definitions or uniformity that no theorem of the five manuscripts supplies. Constants usually fail too.
* **NONE** no corresponding assertion in the five manuscripts.
* **COND** a written conditional derivation of the whole statement from a theorem of the five manuscripts is on record.
* **OUT384** analytic statements served by Family 384, outside this audit.

Tally: CONST 11, HYP 22, NONE 4, COND 1, OUT384 3. The verifier checks every deciding line and the tally. The classes agree with the 41-row closure map of Astra (`astra63_w20_41file_archive_closure_map_and_standalone.md`), whose codes C, H, O, V, E cover the complete external package. The only relabelling is rows 04, 10, 20, which are outside 382 + 383. The closure map has the fuller clause-by-clause text. "Thm" numbers refer to §2. The classes record what the printed theorems of the five manuscripts imply. §10 takes the pinned Lean interfaces as trusted imports and states the residual of each named row exactly.

| # | Archive file:line | Deciding clause | Nearest statement in 382 + 383 | Class | First failing clause | Bridge on our side |
|---|---|---|---|---|---|---|
| 01 | `AbcInequalityFields.lean:68` | abc at fixed degree $d$ with multiplier $2^{2^{((d+3)!)^{160}(n+2)^2}}$ | ABC Thm B at $F=XY(X+Y)$; VOJ three marks | CONST | ABC claims no effective constant (ABC:372). VOJ's is computable without bound (VOJ:287) | B486 gives a free intercept only |
| 02 | `AbcInequalityRationals.lean:40` | `tower 3 (12 * n + 90)` | ABC Thm A; Lean `EffectiveABC` | CONST | Six levels in TeX, four in Lean (§5.1) | None. Needs a new bound at level 1 |
| 03 | `AbcInequalityRelative.lean:54` | `SlopeTwoExplicit`, `SlopeOneExplicit`: relative abc over $k\subset F$ | ABC Thm B; VOJ three marks | HYP | No relative statement with a separated discriminant charge. Constants also missing | None |
| 04 | `ArtinHolomorphy.lean:57` | Artin's conjecture | None | OUT384 | Family 384 | — |
| 05 | `BogomolovMiyaokaYau.lean:313` | Computable bounds for arithmetic BMY in the scheme setting | None | NONE | No statement on arithmetic surfaces | B486 is the arrow from this row to abc. It does not reverse |
| 06 | `BombieriLangConjecture.lean:218` | `ack 17 (g + 5)`; generated clause and hyperbolic finiteness (:221) | VOJ Thm B, Thm C | HYP | Sized data, the entire-curve premise, the Ackermann budget. The generated clause alone is conditional on VOJ (intake OA-07) | Reduction to one qualitative schema (Astra exports audit §1.5) |
| 07 | `BombieriLangHeights.lean:331` | Height bounds with `ack 19 (g + 5)`, `ack 21 (g + 5)` times $1+\log\lvert\mathrm{disc}\rvert$ | VOJ Thm B, with $O_{r,c}(1)$ | HYP | Uniform accounting in the input and the field. Constants | — |
| 08 | `BombieriLangHypersurface.lean:188` | `ack 19 (g + 6)` for general and one-hypersurface forms | VOJ Thm A to C | HYP | One-equation size, charts, height normalization. Constants | Rows 06 and 07 give 08 (closure map) |
| 09 | `ClassGroupsAndFields.lean:129` | `tower 5 (…)` for field counts and class-group torsion | None | NONE | — | — |
| 10 | `DedekindConjecture.lean:22` | Dedekind's conjecture | None | OUT384 | Family 384 | — |
| 11 | `EffectiveFaltings.lean:117` | Computable `a` with `a b ≤ ack 17 (b + 5)` off cosets, and addition laws | VOJ Thm C(i) inside abelian varieties | HYP | Moving presentations, stabilizer quotient. Constants | Row 12 gives 11 (closure map) |
| 12 | `EffectiveFaltingsCosets.lean:376` | `jump^[7] (baseBound …)` | VOJ Thm A | HYP | No jump hierarchy or uniform list guarantee. Constants | — |
| 13 | `EffectiveMordell.lean:51` | $h(P)\le(15\delta d)^{2\cdot10^9d}(1+H+\log\lvert\mathrm{disc}\,K\rvert)+(15\delta d)^{4\cdot10^{16}d}$ | ABC Thm C with $D=\varnothing$, $g\ge2$: $h(P)\le O(\mathcal H+\delta_K)$ | CONST | Same linear shape. No effective constant claimed (ABC:372) | — |
| 14 | `EffectiveMordellSharp.lean:76` | Superelliptic and smooth plane curves, exponent $2\cdot10^8d$ | ABC Thm B, C | HYP | Moving numerical powers, smoothness, normalization. Constants | — |
| 15 | `EffectiveRidout.lean:44` | `ridoutExplicit` | VOJ Thm A on $\mathbb P^1$ with $S$ | CONST | Computable, not printed | Row 18 would give it |
| 16 | `EffectiveRoth.lean:13` | Threshold $2^{2^{64}(n+1)^6(\cdot)^5}$ | VOJ Thm A on $\mathbb P^1$ | CONST | Computable, not printed | — |
| 17 | `EffectiveShafarevich.lean:100` | `SmallModel (ack 28 (b + 5))` | ABC Thm C; VOJ Thm A | HYP | Moduli presentation, inverse model construction, descent cost. Constants | — |
| 18 | `EffectiveSubspace.lean:50` | `singleBound` for the subspace theorem | VOJ Thm A on $\mathbb P^n$ minus hyperplanes | HYP | Exceptional subspaces and thresholds in all ranks. Constants | Internal ranks 2 to 4 (closure map) |
| 19 | `ErdosSzemeredi.lean:52` | `tower 9 (…)` sum-product | None | NONE | — | — |
| 20 | `ExtendedRiemannHypothesis.lean:8` | ERH for Dedekind zeta functions | None | OUT384 | Family 384 | — |
| 21 | `FourTermEquation.lean:23` | $N h(x)\le h(c^{-1})+\mathrm{ack}(13,28)\cdot\#\{\text{bad }v\}+\dots$, $N\ge7$, $N\ne8$ | None in the five manuscripts. The four-term theorem belongs to the unreleased higher-sums paper | HYP | Source not in the release. Septic test, printed budget | Closure map §F |
| 22 | `FueterPolyaConjecture.lean:279` | Integer and rational Fueter–Pólya statements | VOJ Thm B, C | HYP | All-values estimate, numerical power gate | Rows 27, 18, 06 suffice (closure map) |
| 23 | `FueterPolyaExplicit.lean:11` | $x^n+3y^n$ injective on $\mathbb Q^2$ for odd $n\ge T_6(z)$ | VOJ Thm A, computable threshold | CONST | Printed six-fold exponential against an unbounded search | Row 18 gives 23 (closure map) |
| 24 | `HeightConjecture.lean:304` | Stable and Néron height bounds with `ack 28 (g + n + d + 5)` | VOJ Thm A | HYP | Moduli, local metric, slope comparison | Internal slope results (closure map §D) |
| 25 | `LangSilvermanConjecture.lean:353` | Canonical height lower bound with $(2d)^{\mathrm{ack}(32,\dim A)}$ | None | NONE | No canonical-height lower bound in 382 or 383 | Our CM, mixed-CM and non-CM elliptic-product cases are the only support |
| 26 | `MordellPlaneCurves.lean:61` | As row 13 with a genus witness | ABC Thm C | CONST | As row 13 | — |
| 27 | `PolynomialValues.lean:53` | `FewValues ∧ Sectors` | VOJ Thm A, integral nondensity on a fixed surface | HYP | The sector half is conditional on VOJ. No all-fibre density theorem for the other half | Closure map §P |
| 28 | `SerreUniformityQuestion.lean:51` | Surjectivity for $p>2^{2^{2^{360d^2+13}}}$ | EZP Thm 1.1 | HYP | Moving-level residual images are not optima of a fixed immersion. Constants | — |
| 29 | `ShafarevichVarieties.lean:49` | Computable `G` for hypersurfaces with good reduction outside $S$ | VOJ Thm C; EZP | HYP | No uniform good-reduction presentation theorem | — |
| 30 | `SharpMordellConjecture.lean:72` | `nestedBound`, an iterated jump of an Ackermann function | ABC Thm C | HYP | Varying marked data, the printed height bundle | — |
| 31 | `SkolemPositivity.lean:131` | `Computable₂ N ∧ SignThresholdWith N` and nine more computability clauses (:201). No printed constant | VOJ Thm A | COND | None printed. The derivation from VOJ Thm A is the closure map §S | Conditional on VOJ Thm A in effective form |
| 32 | `SkolemProblem.lean:166` | Seven-fold exponential of $k!+H+490$ | VOJ Thm A | CONST | Computable against printed | Row 18 would give it |
| 33 | `SzpiroConjecture.lean:21` | `tower 3 (12 * n + 90)` over $\mathbb Q$; `tower (100 * (d + 1)) (d + n)` over fields (:23) | ABC Thm A with the classical Frey step | CONST | As row 02. Over fields no effective constant (ABC:372) | — |
| 34 | `SzpiroConjectureSharp.lean:238` | $7\cdot2^{2^{((d+3)!)^{160}(36m+42)^2}}+72$ | As row 33 | CONST | As rows 01 and 33 | — |
| 35 | `TorsionConjecture.lean:43` | $(\mathrm{ack}(6,g+9)\,d)^{\mathrm{ack}(6,g+9)}$ | EZP | HYP | Optimality on a fixed variety does not bound torsion over all fields of degree $d$ | — |
| 36 | `UniformBombieriLang.lean:88` | Uniform bound `ack 23 (σ + 1)` over finitely generated fields | VOJ Thm C | HYP | VOJ fixes the variety. No uniform complexity budget | 36 gives 37 (closure map) |
| 37 | `UniformMordellCount.lean:19` | `jump^[16]` of an Ackermann function bounds the point count | VOJ Thm C(i) | CONST | Finiteness, no count of this size | Rows 36 or 38 would give it |
| 38 | `UniformMordellCountSharp.lean:47` | `ack 18 (g + 5)` count and a bivariate model | ABC Thm C | HYP | Inverse model estimate | — |
| 39 | `VojtaConjecture.lean:262` | `threeFold`, `tower 5 (…)` (:252), explicit inequality (:376), both degree regimes | VOJ Thm A | HYP | A degree-independent exceptional set for unbounded degree. Printed towers against a search without bound | None |
| 40 | `ZilberPinkConjecture.lean:269` | `ack 22 (δ + s + 1)`; `ack 26 (δ + s + 1)` (:306) | EZP Thm 1.1, 1.2 | HYP | §5.4 | The cghart port supplies part of the dictionary |
| 41 | `ZilberPinkHeights.lean:383` | `ack 26 (s + 1)`; `ack 20 (s + 9)` (:250); integral models | EZP Thm 1.2 | HYP | §5.4, heights and models | As row 40 |

**Where our Wave-20 machinery helps, and where it does not.**

* **B486** (BMY implies abc at every positive slack, with a free intercept). It points from row 05 to abc. Family 383 gives no arrow into row 05, and a free intercept cannot supply a printed constant in rows 01, 02, 33, 34. Its value is as an independent route to abc if 382 fails.
* **The cghart port.** It is archive-side dictionary for rows 40 and 41 on the pure side. EZP would supply recursive degree bounds for a fixed variety. The missing pieces are uniformity in the datum, heights, and the Ackermann level. Neither side has them.
* **Lang–Silverman (CM and non-CM).** Row 25 has no counterpart in 382 or 383. Our results are the only support and nothing in the external package tightens them.
* **Row 31** is the one place where an external theorem would close an archive statement, through the derivation in the closure map §S. I read §S1 and §S2 and found no flaw: the discrepancy inequality holds because the log-canonical centres of the toric pair are its strata, and the two applications of VOJ Theorem A are to simple normal crossing sub-divisors. The dedicated audit of §S is `astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md`. The route is only as strong as VOJ Theorem A.
* **Rows 05, 09, 18 and 19.** Internal reports on these rows landed while this audit ran: Carbon Seat 4 on the three rows without an external counterpart, and two Astra reports on row 18 under effective Vojta. I read only their ledger rows (§10.4). They do not change the classification, which records what 382 + 383 imply.
* The manuscripts do not claim the archive constants. ABC says only that the archive "state[s] the results without proofs" (ABC:398–402). EZP and VOJ say the same (EZP:358–360, VOJ:536).

## 10. Bridges under the trusted-import policy

From here on the theorems of the comparator challenges at the pin are premises, tagged `[trusted_external_import]`. Every claim below has the form "the imports imply X" or "the imports and R imply the archive clause". Each proof uses only the statement of an import, read from `lean/ComparatorChallenges/*.lean` with `git show`. Nothing was compiled. The tag `independent_audit` below refers to my check of the bridge argument and never to the import.

Three Astra reports written in parallel under the same policy treat most of the other rows: `astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md` (landed `43a303a`), `astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md` (landed `b9a31e3`), and a third on the analytic rows and the Zilber–Pink rows, `astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md` (landed `2e36c68`). I read their sections on the rows below after my own derivations were written. I did not check them. Where they go further than this section I say so and defer to them. The first two do not treat rows 01 to 03. The third lists them in an index (§2.0a there) that refers to R12. Six further Astra reports bear on this section: Lane 4 R11 (landed `c540669`) and R12 (landed `bf8bec8`) on the abc rows, `astra63_w20_6subagent_quant_threshold_smasher.md` (the quant-threshold report, landed `2e36c68`) on rows 01 to 03 in its part Q1 and on row 32 in its part Q4, `astra63_w20_6subagent_closure_pusher_s1_s6.md` (the closure-pusher report, same landing) on rows 06, 40 and 41, a second round of the sixteen-file report on rows 39, 13 and 11 (landed `5dea861`), and a second round of the eleven-file report on row 32 (landed `ba5db2d`). I read them after my derivations were written. R11 I found only after a first version of this report and a first inbox entry were out. It has the substance of A2 and A3, and it showed that one claim of mine was wrong (A1′). The last four landed after that first version, and the quant-threshold report states the two bins of A1′. Carbon seat 11 (`carbon_w20_ultrab_seat11_audit_l4r11_batchcd_and_skolem_k6.md`, landed `35ba8cc`) has since audited R11 and the D1 extension of Intake 6 Batch D and certifies both. Except where I say that I re-derived a formula, I did not check these reports.

### 10.1 The interfaces

| Key | Lean theorems at the pin | Statement used |
|---|---|---|
| EA | `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `log_radical_bound`, `strict_cutoff`, `optimal_multiplier`, `primrec_optimum` (`EffectiveABC.lean:59–106`) | For every real $\delta>0$ and coprime positive $a+b=c$: $c\le\mathrm{cutoff}(\delta)\operatorname{rad}(abc)^{1+\delta}$. Above the height threshold, $(1-\eta)\log c<\log\operatorname{rad}(abc)$. The least multiplier `optimum δ` is attained below the cutoff, and for $\delta=p/q$ its $q$-th power is a primitive recursive rational |
| HA | `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` (`SharpHigherABC.lean:50–64`), used at $n=2$, where the excluded polynomial is 1 | For $\epsilon>0$, $b\ge1$, $u>0$ there is a real $C$ such that for all number fields $F\subset E$ and all $a_0+a_1+a_2=0$ in $E$ with nonzero entries and ratios of degree at most $b$ over $F$: $h(a)\le(1+\epsilon)\big(\operatorname{rad}(a)+T(E/F)\big)+C\,d_F^{\,u}(1+D_F)$ |
| TV | `OAI.NumberTheory.Vojta.truncated_height_inequality`, `height_bound_on_open`, `strong_bombieri_lang` (`TruncatedVojta.lean:281–423`) | In bounded degree and off a proper closed $Z$: $h_{K+D}\le D_F+N^{(1)}_D+\epsilon h_A+C$, with $Z$ chosen before the heights and $C$ real |
| UV | `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality` (`UnboundedVojta.lean:284–299`) | Over a varying base $F\subset E$, for points whose field has degree at most $b$ over $F$: the same with $T(E/F)$ in place of $D_F$ and an extra term $C_u\,d_F^{\,u}(1+D_F)$ for every $u>0$ |
| EV | `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `prescribed_correct` | A partial recursive solver returns the closed set and the constant |
| EZ | `OAI.AlgebraicGeometry.ZilberPink.Effective.computable_degree_bound`, `computable_optimal_listing` | A computable degree bound and a listing of optima for one fixed immersion |

Here $d_F$ is the degree of $F$ over $\mathbb Q$, $D_F=\log|\operatorname{disc}F|/d_F$, and $T(E/F)=\sum_w(e_{w/F}-1)\log Nw/d_E$. HA and UV have no TeX source among the five manuscripts (§6). They are at the pin, so the policy covers them. The closure map already lists these interfaces with their lines. I re-read the statements.

The frozen copies under `trusted_imports/openai_math_0a7d702b/ComparatorChallenges/` are byte-identical to the blobs I read at the pin (seven files compared by SHA-256). In the tag format of `trusted_imports/README.md` the premises used in this section are:

* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.explicit_abc_bound]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.strict_cutoff]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.optimal_multiplier]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.primrec_optimum]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.truncated_height_inequality]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.height_bound_on_open]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.strong_bombieri_lang]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.AlgebraicGeometry.ZilberPink.Effective.computable_degree_bound]`
* `[trusted_external_import | openai/math@0a7d702b | OAI.AlgebraicGeometry.ZilberPink.Effective.computable_optimal_listing]`

### 10.2 Bridge A: abc (rows 02, 01 and 03)

Notation: $e_n=1/(n+1)$. For a tolerance $\eta$ put $m(\eta)=\lceil64000/\eta\rceil$ and $\mathcal U_m=2^{2^{3\cdot2^{50m}}}$, so that `heightThreshold η` is $\mathcal U_{m(\eta)}$. The cutoff at $\delta$ uses the tolerance $\delta/(1+2\delta)$. At $\delta=e_n$ this is $1/(n+3)$, with $w=64000(n+3)$, $\Theta_n=\mathcal U_w$ and $\mathrm{cutoff}(e_n)=3^{\Theta_n}$.

**A1. Literal match and the exact tower bracket.** `[implication | independent_audit | universal]` `explicit_abc_bound δ` is `NaturalInequalityAt δ (cutoff δ)` of `AbcInequalityRationals.lean:17–18`: the same four hypotheses in another order, and the same radical (`n.primeFactors.prod id` against `∏ p ∈ m.primeFactors, p`). So the import gives row 02 with `tower 3 (12 * n + 90)` replaced by `cutoff (1 / (n + 1))`, and

$$
T_4(50w+1)<\mathrm{cutoff}(e_n)<T_4(50w+2),\qquad 50w=3200000(n+3).
$$

Proof: $2^{50w+1}<3\cdot2^{50w}<2^{50w+2}$ gives $T_3(50w+1)<\Theta_n$ and $1+2^{3\cdot2^{50w}}\le2^{2^{50w+2}}$, hence $T_4(50w+1)<2^{\Theta_n}<3^{\Theta_n}<2^{2\Theta_n}\le T_4(50w+2)$. So `explicit_abc_bound` yields row 02 with `tower 4 (3200000 * n + 9600002)`. The closure map has the wider bracket $T_4(w)<\mathrm{cutoff}<T_4(50w+3)$.

**A1′. The tolerance theorem gives a smaller multiplier.** `[implication | independent_audit | universal]` The cutoff is not the best multiplier in the interface. Let $0<\eta<\tfrac12$ and $\eta\le\delta/(1+\delta)$. If $\log c\ge\mathcal U_{m(\eta)}$ then `log_radical_bound` gives $\log c<\log\operatorname{rad}/(1-\eta)\le(1+\delta)\log\operatorname{rad}$. Otherwise $c<e^{\mathcal U_{m(\eta)}}$. In both cases $c\le3^{\mathcal U_{m(\eta)}}\operatorname{rad}^{1+\delta}$. At $\delta=e_n$ with $n\ge1$ take $\eta=1/(n+2)$. Its bin is $w'=64000(n+2)$, and the proof of A1 gives $T_4(50w'+1)<3^{\mathcal U_{w'}}<T_4(50w'+2)$. At $n=0$ the value $\tfrac12$ is excluded, and every $\eta$ in $[64000/128001,\tfrac12)$ has the bin $w'=128001$. So the import yields row 02 with `tower 4 (3200000 * n + 6400002)` for $n\ge1$ and with `tower 4 (6400052)` for $n=0$, and both are below $T_4(50w+1)$.

R11 (`astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md`, §1.12 there, landed `c540669`) applies the tolerance theorem at all tolerances and computes exactly what the family leaves. A possible failure with $\beta=1-\log\operatorname{rad}/\log c$ has $\log c<\mathcal U_{j(\beta)}$ with $j(\beta)=\max(128001,\lceil64000/\beta\rceil)$. The supremum of $\log c-(1+e_n)\log\operatorname{rad}$ over the real pairs that every instance allows is $\mathcal U_{w'}/((w'-1)(n+1))$ for $n\ge1$ and $\mathcal U_{128001}$ for $n=0$. I re-derived both formulas, and Carbon seat 11 certifies the same supremum in its audit of R11 (§1.1 there). The Q1 part of the quant-threshold report (§2.1 there) reads the same two bins off the nested definitions: $64000(n+3)$ for the cutoff, and $\max(128001,64000(n+2))$ for the tolerance theorem used directly. To these two reports this paragraph adds only the bracket in the archive's notation. A first version of this report, and the inbox entry published with it, called `tower 4 (3200000 * n + 9600002)` the least statement of the archive's shape that the import yields. That was wrong.

**A2. The exact residual of row 02.** `[equivalence | independent_audit | universal]` By `optimal_multiplier` the valid real multipliers at $\delta$ are exactly the numbers at least $\mathrm{optimum}(\delta)$. So, given EA,

$$
\text{row 02}\iff\forall n:\ \mathrm{optimum}(e_n)\le T_3(12n+90).
$$

By `primrec_optimum` there are primitive recursive $v_1,v_2$ with $\mathrm{optimum}(e_n)^{n+1}=v_1(n)/v_2(n)$. Row 02 is then the $\Pi_1$ sentence $\forall n:\ v_1(n)\le T_3(12n+90)^{n+1}v_2(n)$ about a function the import declares computable. Each instance is a finite search below $\mathrm{cutoff}(e_n)$. None is feasible. Intake 6 Batch D (`astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md`, D1 extension, landed `b005382`) has the same reduction as a primitive recursive test on one maximizing triple from `primrec_maximizers`, with the finite band $T_3(12n+90)<c<\mathrm{cutoff}(e_n)$ at each index. I derived A2 without having read it. It was on record first. R11 (§1.12 there) also has it, as the integer comparison $v_1\le v_2\,T_3(12n+90)^{n+1}$ from the same two theorems. A2 adds nothing to these two reports. Carbon seat 11 has since certified the reduction of Batch D (§1.3 there).

**A3. The import proves no deciding inequality.** `[theorem | independent_audit | universal]` The closure map (§A there, audited in `astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md`) shows that for a triple with $c>T_3(90)$ the inequalities of row 02 for all $n$ together are equivalent to the single one at its active index $i$. In that shell $c<T_3(12i+103)$ and $\log_2c>(i+1)L_i$ with $L_i=T_2(12i+90)$. The deciding inequality is $\log_2\operatorname{rad}\ge\frac{i+1}{i+2}(\log_2c-L_i)$, and its right side exceeds $\frac{i}{i+2}\log_2c$. The Astra Lane 4 report R12 (`astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md`, §1.2 there, landed `bf8bec8`) gives the shells with exact edges: the index $n$ is active for $U_{n-1}<\ln c\le U_n$, where $U_n=(n+2)^2\ell_{n+1}-((n+2)^2-1)\ell_n$ and $\ell_n=\ln T_3(12n+90)$. I checked this formula: it is the comparison of the two lower bounds for the radical at $n$ and $n+1$, cleared of denominators. R11 (§1.12 there) selects the index by the radical instead, and its errata row `L4-R11-ABC-SCALAR` records that the supremum of A1′ exceeds the archive intercept at every index. A3 is that fact read shell by shell. The Q1 part of the quant-threshold report (§1.1 there) has the same shells as windows $A_{n-1}<c\le A_n$ with $A_n=e^{U_n}$ and credits R12 for them. Its §2.1 notes at $n=99$ that the cutoff lies above the upper end of the window.

Every instance of EA has a tolerance $\eta\in(0,\tfrac12)$: the $\eta$ of `log_radical_bound`, or $\eta=\delta/(1+2\delta)$ for `explicit_abc_bound` and `strict_cutoff` at the exponent $\delta$. It says something about a triple only if $c$ is above its height threshold or its cutoff, so only if $T_2(3\cdot2^{50m})<\log_2c$ with $m=\lceil64000/\eta\rceil$. In the shell of index $i$ this forces $2^{50m}<4i+35$.

* At the deciding exponent $\delta=e_i$ the tolerance is $1/(i+3)$ and $2^{50m}=2^{50w_i}$ is far above $4i+35$. The triple lies below the cutoff of its own deciding inequality: $c<T_3(12i+103)<T_4(50w_i+1)<\mathrm{cutoff}(e_i)$. R12 has the same comparison at the deciding bin (§1.5 there). The larger tolerance $1/(i+2)$ of A1′ changes nothing here, by the bound $2^{50m}<4i+35$.
* For $i<2^{6400048}-8$ no instance applies at all, because $\eta<\tfrac12$ gives $m\ge128001$.
* For larger $i$ an instance that applies has $\eta>3.2\cdot10^6/\log_2(4i+35)>3/i$, and $\delta>\eta$ when it has an exponent. Then `log_radical_bound` gives $\log_2\operatorname{rad}>(1-\eta)\log_2c$, `strict_cutoff` gives $\log_2\operatorname{rad}>(\log_2c+\delta)/(1+\delta)$, and `explicit_abc_bound` gives less. Each of these bounds is below $\frac{i}{i+2}\log_2c$.

`optimal_multiplier` and the two primitive recursive statements carry no numerical bound. So **no instance of EA, applied to a triple, gives a lower bound for its radical as strong as its deciding inequality.** What EA does prove at the index $n$, the inequality for $c\ge\mathrm{cutoff}(e_n)$, follows from the deciding inequalities of those triples. After trusting EA the deciding inequality is still unproved for every triple above $T_3(90)$, the same set as before. Where an instance applies, which needs $i\ge2^{6400048}-8$, it confines a failure to $\frac1{i+2}<1-\log\operatorname{rad}/\log c<\eta$ and settles nothing. R11 and R12 work in these bins, and R12 bounds the number of failures that share the same three excess factors. I did not check that. What A3 adds to them is the reading by shells: the first shell in which any instance applies, and the bound $3/i$ on the tolerances above it. What changes is the form of the problem at a fixed index: a finite band instead of an infinite range (A2).

**A4. Degree-one slices.** `[implication | independent_audit | class]` For $x=p/q\in\mathbb Q\setminus\{0,1\}$ in lowest terms, $\{|p|,|q|,|p-q|\}$ is an admissible triple $a+b=c$, the primes where $x$ or $x-1$ is not a unit are the primes of $abc$, $h(x)=\log\max(|p|,|q|)\le\log c$, and $\operatorname{disc}\mathbb Q=1$. A field of degree one is $\mathbb Q$. Hence the least intercept in `SharpInequalityAt 1 δ` (`AbcInequalityFields.lean:45–47`) is $\log\mathrm{optimum}(\delta)$. EA bounds it by $\Theta\log3$ through the cutoff, and by the smaller supremum $s$ of A1′ through the tolerance theorem: at $\delta=e_n$, $s=\mathcal U_{w'}/((w'-1)(n+1))$ for $n\ge1$ and $s=\mathcal U_{128001}$ for $n=0$. At $\delta=1+e_t$ a positive excess needs $\beta>\delta/(1+\delta)>\tfrac12$, so only the bin 128001 matters and $s=\mathcal U_{128001}$ for every $t$. Comparing $s$ with the printed intercepts:

| Clause at the rational slice | Printed intercept | Does the import reach it? |
|---|---|---|
| Row 01, `SharpInequalityAllDegrees` at $d=1$ (`:57–58`) | $T_3(24^{160}(n+2)^2)$ | **Yes, for every $n$**, since $50w+2\le24^{160}(n+2)^2$. R11 (§1.8 there) has this for every point with a rational power, in every ambient field, and Q1 of the quant-threshold report (§2.1 there) for points whose image under one of several maps of degree at most 6 has a rational power. Carbon seat 11 (Theorem 1.2A there) claims it for a further class, the preimages of rational points under Chebyshev maps |
| Row 01, `SharpInequalityFixedDegree` at $d=1$ (`:68`). Row 03, `RelativeAt` at $r=1$ and $k=\mathbb Q$ (`AbcInequalityRelative.lean:25–36`) | $T_2(24^{160}(n+2)^2)$ | No, for every $n$: $3\cdot2^{50w'}>24^{160}(n+2)^2$. R11 (§2 there) notes it. By Q1 of the quant-threshold report (§2.1 there) the comparison turns for rational points in an ambient field of large degree, at $n=99$ from degree 131072 on. I did not check that |
| Row 01, third conjunct (`:76–78`), and row 03, `SlopeOneExplicit` (`:56–57`), at $F=\mathbb Q$ | $T_2(65536(t+2))$ | No, for every $t$ |
| Row 03, `SlopeTwoExplicit` (`:54`) at $F=\mathbb Q$, exponent $2+e_t$ | $2^{(4096(t+1))^{864}}$ | No for $t+1\le2^{j_1-1}$, yes for $t+1\ge2^{j_1}$, where $j_1=\lfloor2^{6400045}/9\rfloor-11$. Through the cutoff alone the threshold is $j_0=\lfloor2^{9599995}/9\rfloor-11$ |
| Row 02 (`AbcInequalityRationals.lean:40`) | $\log T_3(12n+90)$ | No, for every $n$ (R11, `L4-R11-ABC-SCALAR`) |

"No" means that $s$ exceeds the printed intercept: real pairs that every instance of EA allows violate the clause. It does not mean the clause fails. These are scalar witnesses and not triples, as R11 stresses. The true intercept is $\log\mathrm{optimum}$. The one "yes for every index" is a clause without weight: the Lean arrow `abcFields_statement_iff` (`attacks/wave-12/fable_audit_w12_p04_p16_lean_addendum.md`) shows that the first conjunct of row 01 follows from the second. The errata row `DS-02` already records that the degree-one specialization of the field intercepts is weaker than row 02. For the Szpiro rows 33 and 34 the Astra eleven-file report (§1.7 there) makes the corresponding comparison: at rational $j$ the cutoff is below the ordinary field intercept $7\,T_{100(d+1)}(d+i)+72$, so EA pays that slice, and it is not below the sharp intercept uniformly. I did not check it.

**A5. Number fields: free intercepts and nothing more.** `[implication | independent_audit | class]` Apply HA at $n=2$ with base field $\mathbb Q$, $E=F$, $a=(x,1-x,-1)$ and $b=d_F$. Then `tupleHeight a` is at least `absoluteLogHeight x`, `radical a` equals `logarithmicRadical x`, $T(F/\mathbb Q)\le D_F$ because the exponent of the different is at least $e-1$, and `cost u ℚ` is 1. So for every $d$ and $\epsilon>0$ there is a real $C$ with `SharpInequalityAt d ε C`. Let $\sigma(d,\epsilon)$ be the least such $C$. By monotonicity in the constants alone:

* row 03 `RelativeAt`, hence `AbcRelativeFixedDegree` and (at $m=1$) the second conjunct of row 01, follows from $\sigma(rm,e_n)\le T_2(P)\,(1+\log m)^{T_1(P)}$ for all $m\ge1$, with $P=((r+3)!)^{160}(n+2)^2$;
* the third conjunct of row 01 and row 03 `SlopeOneExplicit` follow from $\sigma(d,e_t)\le T_2(2^{16}(t+2))\,(1+\log d)^{T_1(2^{13}(t+2))}$;
* row 03 `SlopeTwoExplicit` follows from $\sigma(d,1+e_t)\le2^{(4096(t+1))^{864}}(1+\log d)^{2^{60}}$.

So rows 01 and 03 follow from three growth bounds on one function of two variables. The second conjunct of row 01 (the first bound at $m=1$) and `SlopeTwoExplicit` (the third bound) are these bounds exactly. The other clauses are weaker than the bounds displayed for them: `RelativeAt` over a base other than $\mathbb Q$ also charges the discriminant of the base, and the third conjunct of row 01 and `SlopeOneExplicit` charge the discriminant of $F$ with a larger coefficient. The imports give $\sigma<\infty$ (HA) and $\sigma(1,\delta)\le\Theta(\delta)\log3$ (EA), and nothing on the growth in $d$. The closure map reads HA with base field $k$ and records the loss of the polylogarithm and of the separated discriminant charge. With base field $\mathbb Q$ the shape of every clause is exact, and the whole residual moves into the dependence of the HA constant on the degree cap $b$. R12 (§1.2 and §2 there) reduces the same six clauses by another route: to points below one explicit height cap for each intrinsic degree and index, and then to one finite maximum of lower bounds for the radical. I did not check it. R11 (§1.6 there) makes the same specialization over $F/k$ with the cap $r$ and gets $h\le\frac{n+2}{n+1}(R_F+\delta_F-\delta_k)+C(r,n,u)\,d_k^{\,u}(1+\delta_k)$, which at $k=\mathbb Q$ is the free intercept above. Its §2 notes that the interface supplies no modulus as $u\to0$. Its errata row `L4-R11-U-COST` shows by $\exp\sqrt{\ln d}\le e^{1/(4u)}d^u$ that such constants cannot be turned into a power of the logarithm by optimizing $u$. Carbon seat 11 (§4 there) adds an obstruction to reading HA over a base $k$ of large degree: the cost term of HA multiplies the discriminant of $k$ by $d_k^{\,u}$, and `RelativeAt` allows it only a coefficient independent of $d_k$.

### 10.3 Bridge V: row 39

`VojtaConjecture.Statement` is `vojtaExplicit ∧ vojtaBothDegrees` (`VojtaConjecture.lean:384–386`). The internal Lean arrow `vojta_statement_iff_explicit` (`attacks/lean_direct/DirectArrow_Fable_RemainingArchive.lean:726`) shows that the second conjunct follows from the first. So the row is equivalent to `vojtaExplicit`, and V3 below is the whole residual. V1 and V2 say what the imports give for the qualitative conjunct. They do not reduce the row. V2 also yields a necessary condition for it. The second round of the Astra sixteen-file report (`astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md`, landed `5dea861`) reads the row the same way and cites the same arrow.

**V1. Bounded degree.** `[implication | unchecked | class]` The first half of `VojtaBothDegrees` (`:350–354`) has the quantifier structure of TV: for each degree bound $r$ a proper closed $Z$, then for each $S$ and each choice of Weil functions a real $C$, with error $D_F+C$. Two differences are harmless. TV fixes its counting model before $Z$ and the archive fixes $Z$ before $S$: apply TV with one model, and note that a change of $S$ moves the truncated count by an amount bounded in terms of $S$ and the Weil function. The archive allows any field of degree at most $r$ containing the point and TV uses the least one: a larger field lowers the count by at most the ramification excess, which the larger $D_F$ pays (closure map, row 39). What is left is the dictionary between the archive's `Arithmetic.CompleteVarieties.Variety`, with its divisors, local heights and truncated counts (`:99–186`), and the scheme-theoretic data of TV. The archive count is a sum of $\min(\text{local height},\log Nw)$ over all places outside $S$. The count of TV is a sum of $\log Nw$ over the primes where the point meets $D$ on a model. Matching the two is the content of the dictionary. I did not write it, and of those archive lines I read only the signatures. The Astra sixteen-file report (§7 there) writes this dictionary out in prose, with the comparison of the two counts and the change of field, and records it as awaiting review. I did not check it.

**V2. Unbounded degree.** `[equivalence | independent_audit | class]` The second half (`:355–359`) asks for one $Z$ and one $B$ with error $C\,\log(2d_F)^B(1+D_F)$. UV with $F=E$ and $b=1$ gives one $Z$ and, for each $u>0$, the error $C_u\,d_F^{\,u}(1+D_F)$. Fix the data and $Z$, let $C_u$ be the least constant, and work up to the dictionary of V1. Then the archive inequality holds with this $Z$ if and only if $C_u=O(u^{-B})$ as $u\to0$ for some $B$. If $C_u\le c\,u^{-B}$ on $(0,1]$, take $u=1/(1+\log d)$: then $d^u\le e$ and $1+\log d\le\log(2d)/\log2$. Conversely $\sup_d\log(2d)^Bd^{-u}\le2^u(B/(eu))^B$. The import asserts $C_u<\infty$ and nothing about its growth. The closure map notes that $d^u$ for every $u$ does not give a fixed power of the logarithm, and the Astra sixteen-file report makes the same specialization and the same remark on the order of the quantifiers. The equivalence is the addition. The example behind its "only if" is on record in R11 (`L4-R11-U-COST`): constants $e^{1/(4u)}$ allow the error $\exp\sqrt{\ln d}$. Since this half is a conjunct of the row, it gives a necessary condition for row 39, up to the dictionary: for each datum there must be a proper closed $Z$ and a $B$ with $C_u=O(u^{-B})$ for that $Z$. The second round of the Astra report (§10 there) gives a datum on the projective line and a point of large prime degree at which the error that UV permits does not pay the unbounded-degree test of the explicit clause. It presents this as a test of the inference from UV, not as a failure of the archive statement. I did not check it.

**V3. The explicit half.** `[implication | independent_audit | class]` `vojtaExplicit` (`:334–345`, `:376`) fixes the exceptional set: the supports, the complement of the charts, the locus where the first big section is not a unit, and every hypersurface $H(\tau)=0$ in the chart coordinates with $\deg H\le e$ and coefficient sum at most $2^e$ (`:312–314`). Here $e=\max(G(g),B)$, $G(g)=T_5(10^{16}(g+1)^5)$ and $B=T_3\big((j+2)^{2^{2\cdot10^{15}(b+1)^5}}\big)$ (`:252`, `:262`). EV returns some closed set and some integer. The clause needs that set inside the explicit one and that integer below $B$ plus the Weil term. This is a bound on the size of the solver output in terms of the size $g$ of the input, and EV contains none. Two results show that the bound is not automatic. Prescribing the constant forces a large exceptional set (§5.3: at least $1.88\cdot10^{20}$ points for the degree-154 form). And by the ledger row `row18_subspace_r2` a valid EV output cannot be bounded even at prescribed intercept zero. The Astra sixteen-file report (§2 and §7 there) reduces the universal inequality of this clause to two endpoint tests at the exact degree with the empty omitted set, and reaches the same conclusion: the imports pay neither the exact exceptional set nor the printed error. Its second round carries the two tests further: a chart at every place, a feasible modulus of explicit size, descent of the worst case to the field of the point, and two ranges in which both printed errors suffice. It leaves the points of large height. I did not check it.

### 10.4 The other rows named in the redirect

Each line states what the imports give in the vocabulary of the row and what is left. Where the closing argument belongs to another report I cite it. I did not re-derive it.

| Row | Import | What follows | Exact residual |
|---|---|---|---|
| 18 `EffectiveSubspace` | EV, TV on projective space minus hyperplanes | By the two Astra reports on row 18 (ledger rows `row18_subspace_r1`, `row18_subspace_r2`): a computable cutoff in every rank together with the printed normal bound $4^r(r+1)^2(1+H)$. Carbon seat 7 has since certified it (errata row `carbon_ultrab_seat7`), and an Opus 5.5 seat has audited the all-rank descent again (errata row `opus55_s2_s3_audits`) | The printed threshold `singleBound`. It needs control of the size of the exceptional set, the obstruction of V3 |
| 32 `SkolemProblem` | EV, through the closure map §S | Computable bounds and four whole clauses of the row (ledger row `astra_41file_sfpd`; clauses 1, 2, 4 and 5 in the Astra eleven-file report §1.4) | The printed cutoffs $T_7(k!+H+490)$ for the first zero, the period and the signs: a running-time bound for the solver. Carbon paid seat 2 claims them without imports for order at most 4 (zeros and period) and for simple recurrences of order at most 5 (signs). The archive audit landed in `5691b9c` refutes one inference of the signs argument by a recurrence of order 4 that is negative at exactly one index (errata row `audit_5691b9c_skolem_bmy`, which keeps the printed bound as the target). The Q4 part of the quant-threshold report (§1.5 and §4.5 there) confirms the counterexample, replaces the inference by a height-dependent bound for order at most 5, and claims the two endpoint predicates for simple recurrences through order 9. The second round of the eleven-file report (§1.4 there) derives the first-zero cutoff from the period clause, which leaves two clauses. Carbon seat 11 (§1.4 there) verifies the counterexample and the repair, and also claims the signs clause for simple recurrences through order 9. I checked none of these |
| 13 `EffectiveMordell` | TV `height_bound_on_open` on one curve of genus $g\ge2$ with empty $D$ | By my reading of the statement the exceptional locus is empty and the slope threshold is $(2g-2)/\deg H$. So for each fixed curve and degree bound, $h_H(P)\le A\,D_F+C$ for every $A>\deg H/(2g-2)$. The Astra sixteen-file report (§8 there) goes further: it bounds singular affine points by a resultant, and it turns EV with a prescribed negative constant into a finite cut for each curve. Its second round (§6 and §9 there) reduces the smooth affine points to one moving binary form and states the numerical comparison that is missing | Uniformity over all equations of degree at most $\delta$ and height at most $H$ with an intercept linear in $H$. No comparator states it. The curve theorem of the abc paper (ABC:229–237, row 13 of §9) has that shape with an unspecified constant. Then the printed $(15\delta d)^{2\cdot10^9d}$ and $(15\delta d)^{4\cdot10^{16}d}$ on the smooth points |
| 11 `EffectiveFaltings` | TV `strong_bombieri_lang`, `height_bound_on_open` | Finiteness off the exceptional locus for one fixed presentation | A computable `a` with `a b ≤ ack 17 (b + 5)` that is uniform in the presentation, the stabilizer quotient, and the addition laws (closure map, row 11; row 12 gives row 11). The Astra sixteen-file report (§10 there) states the residual as one height inequality. Its second round (§16 there) claims the off-coset alternative, without imports, at points isolated in the zero set, hence for every presentation with $r\le3$ |
| 06 `BombieriLangConjecture` | TV | The qualitative nondensity and the generated clause, up to a dictionary (closure map, row 06; intake OA-07). Intake 7 Batch E and the Astra sixteen-file report (§7 there) derive both under the import rule. The closure-pusher report (§1.4 there) treats the same clauses and leaves the size of the exceptional set and the hyperbolicity input | Sized forms with `ack 17 (g + 5)`, and the hyperbolic clause, which needs row 17 |
| 40 `ZilberPinkConjecture` | EZ | Finiteness of optima for an immersed mixed Shimura variety. The two qualitative conjuncts (`:241–243` and its pure analogue) are stated for intrinsic period domains. I did not check that they follow. The Astra sixteen-file report (§11 there) lists what a dictionary would have to preserve. The third Astra report (§1.9 and §1.10a there) claims the pure qualitative conjuncts on paper under EZ, through a congruence base and a finite transfer, and the mixed ones for a family of translations. The closure-pusher report (§1.3 there) extends that family and claims that the pure `ModelHeights` of row 41, for the specified models, gives the printed pure `EffectiveBound`. I checked neither | `EffectiveBound` (`:268–269`, `:305–306`): the bounds `ack 22` and `ack 26` of $\delta+s+1$, uniform over all small data and over every period point, a continuum for each $s$ |
| 41 `ZilberPinkHeights` | EZ | Nothing beyond row 40. Intake 7 Batch E treats the pure case of the full modular group without imports. The third Astra report (§1.10a there) and the closure-pusher report (§1.3 there) add the mixed data of a translation family in every rank | Models, congruence subgroups, integer equations and heights with `ack 20` and `ack 26`. A degree bound does not bound heights (Carbon audit) |

### 10.5 The count under the policy

* Whole files that follow from the imports of Family 383, on paper: row 31 (`SkolemPositivity`) through the closure map §S, which now has three internal audits, and row 27 (`PolynomialValues`) through the Astra eleven-file report with a Carbon audit. The ledger at `4abe889` counts both as closed on paper under the trusted-import gate, together with row 20 from Family 384. I checked neither derivation, and §9 still books row 27 as HYP on the earlier state. Neither is formalized. Of the ten rows named in the redirect: **0**. Rows 04, 10 and 20 depend on Family 384 and are outside this report.
* Clauses that follow: the first conjunct of row 01 at degree one (redundant), row 03 slope two over $\mathbb Q$ beyond an index of double-exponential size, the bounded-degree half of row 39 up to a dictionary, and the free-intercept forms of rows 01 and 03. The Astra eleven-file report adds the ordinary field intercept of rows 33 and 34 at rational $j$. Its second round (landed `ba5db2d`) proposes paper closures of rows 23 and 22 from `log_radical_bound` together with lemmas of the Vojta and abc manuscripts that are outside the frozen comparator interfaces. They are marked unchecked there, the ledger has not taken them, and I did not read the proofs.
* What would close the constants is of one kind in every family: a quantitative statement that the imports do not make. For abc it is the growth of $\sigma(d,\epsilon)$, three levels with slope 12 at $d=1$ and polylogarithmic in $d$. For Vojta it is a size bound on the EV output, and $C_u=O(u^{-B})$. For Zilber–Pink it is uniformity in the datum with an Ackermann bound.
* Our own machinery is not changed by the policy. B486 supplies a free intercept, and HA now supplies the same as an import. The Lean arrows from `AbcInequalityRelative` to `AbcInequalityFields` and to the rational statement at the field tower (`attacks/lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean`) reduce rows 01 to 03 to row 03. The cghart port and the Lang–Silverman results stand where §9 left them.

## 11. Question (d)

*Does the arithmetic tensor geometry of Family 382 instantiate the unified foundational structure of the integers that we have been seeking, or is it flawed, or orthogonal to the missing abc, Frey and Lang–Silverman mechanism?*

It is not shown to be that structure, and it is not shown to be flawed.

1. **The layer that can be checked is ordinary.** For matrices the comparison of ADC Theorem A is the product formula with the power-mean inequality, and ATG Lemma 16.3 is geometry of numbers. Both hold verbatim over $\mathbb F_q[t]$, where abc fails. This layer is a bookkeeping language for heights. It is orthogonal to the abc mechanism.
2. **If the package proves abc, the arithmetic is in two places that I did not referee.** One is the comparison for tensors of order at least three, through the November 24 paper. The other is the Witt-vector count of ABC, the one ingredient without a function-field analogue. The Astra reports R9 and R10 find that the November inputs to the two-terminal argument survive at their scope. Nobody on our side has refereed the Witt count.
3. **Frey and Szpiro.** Nothing new. The package goes through abc and the classical Frey step.
4. **Lang–Silverman.** Orthogonal. No lower bound for canonical heights occurs in 382 or 383.
5. **Against the archive the package is orthogonal in a precise sense.** It supplies existence and computability. The archive asks for printed constants and for uniformity. §10 states the difference for each named row as a quantitative statement that the imports do not make.

The decisive test of the package is not another reading. It is a kernel replay of `ComparatorChallenges/EffectiveABC.json` on the pinned toolchain. Under the present policy that replay is not requested and the theorem is carried as an import.

## 12. Overlap with internal documents, and what is added here

| # | Document (landing commit) | Overlap with this report |
|---|---|---|
| 1 | Intake `history/external-mining-20261212/five-bin/claims/openai.md` (`350a94c`) | OA-05, 06, 07, 08, 09, 16, 19, 37: the negative controls and the degree-154 form |
| 2 | `astra63_w20_hostile_audit_openai_math_382_384_0a7d702.md` (`fe1ff44`) | Audit of twelve manuscripts: the graph, the two-point model, the uniformity gate in EZP, the lines importing the nine-fourths paper, the separation of Witt vectors from Frobenius triples, a Lean scan |
| 3 | `astra63_w20_41file_archive_closure_map_and_standalone.md` (`0a1340a`) | The 41-row map against the complete package, the Lean interfaces with the specialization $(x,1-x,-1)$, §A (active index), §S |
| 4 | `carbon_w20_ultrab_seat1_audit_openai_vojta_zp_monodromy_0a7d702.md` (`efbef66`) | VOJ, EZP and MON, and the height counterexample on $Y(1)^3$ |
| 5 | `astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md` (`5401727`) | Audit of §S and §A of the closure map |
| 6 | `carbon_w20_crossfamily_audit_0a1340a_fe1ff44.md` (`4394968`) | Cross-audit of 2 and 3: graph, two-point gap, Lemma 16.3, the proof-search lemmas, Lean forensics, negative controls |
| 7 | `astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md` (`c920367`), `astra63_w20_lane4_r10_abc_tower3_single_target_and_n_primitives_audit.md` (`a40cb1c`) | Parameter floors of the abc proof, and why three levels are out of its reach |
| 8 | `astra63_w20_hodge_h1_and_3exports_audit.md` (`d8d3805`) | The proof of the transport theorem |
| 9 | `astra63_w21_pro_fleet_replan_quantitative_specs.md` (`90accb3`) | The necessity $3s^{50}<12n+90$ |
| 10 | `astra63_w20_effective_subspace_row18_allrank_descent.md` (`4d3a2ee`), `astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md` (`a40cb1c`) | Row 18 under EV, and the fact that an EV output need not be bounded |
| 11 | `astra63_w20_intake4_batch_b_p0p1_arithmetic.md` (`fec1f69`) | Rational abc gives the printed field Szpiro bounds at rational $j$ |
| 12 | `attacks/wave-12/fable_audit_w12_p04_p16_lean_addendum.md` (`5ba5c3c`), `attacks/lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean` (`125b303`), errata row `DS-02` | The first conjunct of row 01 is redundant, row 03 gives row 01, and the degree-one barrier |
| 13 | `astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md` (`b005382`) | D1 extension: each inequality of row 02 as a primitive recursive test on one maximizing triple, and the finite band below the cutoff |
| 14 | `astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md` (`43a303a`) | Row 39 under the imports: a prose dictionary to TV, the degree comparison, UV at $F=E$ and $b=1$, an endpoint reduction of the explicit clause. Rows 06, 11, 13, 40 and 41 |
| 15 | `astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md` (`b9a31e3`) | Rows 31 and 27 closed on paper under EV. The clauses of row 32. EA against the Szpiro intercepts of rows 33 and 34 at rational $j$ |
| 16 | `astra63_w20_intake7_batch_e_p1_geometry.md` (`74f7edd`), `carbon_w20_paid2_erh384_bridge_and_skolem_row32.md` (`b005382`), `carbon_w20_ultrab_seat7_audit_row18_intake2_l2r13.md` (`6008579`), `opus55_bedrock_w20_audit_41file_s_s04_l2r12_l4r8_guo.md` (`43a303a`) | The qualitative clauses of row 06 under the import rule. Row 32 for small order without imports. Certification of the row-18 result. A third audit of §S |
| 17 | `attacks/lean_direct/DirectArrow_Fable_RemainingArchive.lean` (`45c2263`) | `vojta_statement_iff_explicit`: row 39 is equivalent to its explicit clause |
| 18 | `astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md` (`bf8bec8`) | Row 02 over all indices as tests on height bands with exact edges, the band against the EA threshold at the deciding bin, the number of failures per excess profile. Rows 01 and 03: one height cap for the six field clauses, and the residual as one finite maximum |
| 19 | `astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md` (`5dea861`) | Row 39: the explicit clause as two tests, charts, a feasible modulus, two ranges where both printed errors suffice, and a point of large degree where the error permitted by UV does not pay the unbounded test. Row 13 reduced to one moving binary form, and the off-coset alternative of row 11 at isolated points |
| 20 | `astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md` (`c540669`) | Under the abc import: the tolerance theorem at all tolerances with the exact supremum it leaves (`L4-R11-ABC-SCALAR`), row 02 as an integer comparison on the optimum, the first conjunct of row 01 for points with a rational power, HA at $(x,1-x,-1)$ over $F/k$, and why free constants cannot be optimized into polylogarithms (`L4-R11-U-COST`). Found only after a first version of this report was closed |
| 21 | `astra63_w20_6subagent_quant_threshold_smasher.md` (`2e36c68`) | Q1: the shells of row 02 as windows, the two bins $64000(n+3)$ and $\max(128001,64000(n+2))$ of the abc interface, the first conjunct of row 01 for a larger class of points, and the fixed-degree clause for rational points in fields of large degree. Q4: the counterexample to one inference of the row-32 signs claim, and a repair. Landed after the first version |
| 22 | `astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md`, `astra63_w20_6subagent_closure_pusher_s1_s6.md` (`2e36c68`) | Rows 40 and 41: the pure qualitative conjuncts under EZ, a translation family for the mixed ones, pure `ModelHeights` giving the pure `EffectiveBound`. Row 06. An index of rows 01 to 03 that refers to R12. Landed after the first version |
| 23 | `history/archive-audit-20261212/discrete.md` (`5691b9c`), `astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md` (`ba5db2d`) | Row 32: a refuted inference in the signs claim of Carbon paid seat 2, and the first-zero cutoff from the period clause. Proposed closures of rows 23 and 22 from `log_radical_bound` and manuscript lemmas |
| 24 | `carbon_w20_ultrab_seat11_audit_l4r11_batchcd_and_skolem_k6.md` (`35ba8cc`) | An audit that certifies R11, with the supremum of A1′, and the D1 extension of Batch D. The first conjunct of row 01 on a Chebyshev class. An obstruction to HA over a base of large degree. Row 32: the counterexample and the repair again. Landed after the first version |

**Found independently and already on record there.** The acyclic graph. The two-point model and its saturation. Lemma 16.3. That abc and Vojta do not use the transport theorem. The static Lean scan. The level counts 3, 4 and 6 and the budget inequality. The D1, Pell and reducible-order controls. The classes of the 41 rows. The proof-search lemma. The lines importing the nine-fourths paper. The idea that Witt vectors separate characteristic zero from Frobenius triples. The specialization of HA at $(x,1-x,-1)$ and the remark that $d^u$ for every $u$ gives no fixed power of the logarithm. Each inequality of row 02 as a finite test below the cutoff (Intake 6 Batch D). For row 39: UV at $F=E$ and $b=1$ with the remark that the order of the quantifiers leaves $C_u$ unbounded, the absence of a size bound in EV, and a dictionary to TV (Astra sixteen-file report). That every triple of a shell lies below the EA threshold of its deciding bin (R12). The $\Pi_1$ form of row 02, the restriction that all tolerances leave, the first conjunct of row 01 at rational points, the free intercept from HA over $\mathbb Q$ and the missing modulus as $u\to0$ (R11). The two bins of the abc interface, and the shells as windows (Q1 of the quant-threshold report).

**Added by the audit (§1 to §9).**

1. The hypothesis list of ADC H.1 verbatim, and the search in every reference style: no manuscript of Family 383 calls the transport theorem. EZP re-proves its first and third assertions (EZP:8076–8182, 8442–8512). The Monodromy paper calls the third on three lines. This sharpens the ledger sentence that Zilber–Pink "requires H.1".
2. The manuscript's own statement of the uniformity burden for the computable bound (EZP:2284–2289, 2396–2397, 6837–6838) and the form of the replacement, a checklist at EZP:6861–7231. The Astra audit had named the line ranges as a gate.
3. The Lean abc theorem cites a paper absent from the release and is stronger than the TeX theorem. Five closure digests, the environment reset in a theorem module, and the `Cut` encoding.
4. The forced exceptional range for the constants $-60$ and $-42$ on the degree-154 form, and the monomial count.
5. The split triple at $r=67121$ violates abc with constant one at exponent $1+1/511$.
6. The exact run of the matrix comparison over $\mathbb F_2[t]$ and $\mathbb F_3[t]$.
7. A description of the two arguments that ADC imports from the nine-fourths paper. The lines were already listed.
8. TeX line references for the three exponential levels of §5.1. The analysis is credited to R9 and R10.

**Added by the bridge work (§10).**

9. The exact brackets for the cutoff and for the smaller multiplier of the tolerance theorem (A1, A1′), and the reading of R11's restriction by height shells: no instance applies below the shell $2^{6400048}-8$, and above it every tolerance that applies exceeds $3/i$ (A3). The substance of A2 and A3 is in Intake 6 Batch D, R11 and R12, and the smaller multiplier itself is in R11 and in Q1 of the quant-threshold report.
10. The table of degree-one slices in one place, with the slope-two threshold $j_1$ over $\mathbb Q$ (A4). Its first two rows are in R11, and Q1 of the quant-threshold report has the fixed-degree clause for rational points in fields of large degree.
11. Rows 01 and 03 from three growth bounds on $\sigma(d,\epsilon)$, with HA read over the base field $\mathbb Q$ so that the discriminant charge stays separated (A5). The free intercept and the missing modulus are in R11.
12. For row 39: the equivalence of the unbounded half, for a fixed exceptional set, with $C_u=O(u^{-B})$, and the necessary condition it gives for the row (V2). V1 and V3 are in the Astra sixteen-file report and its second round in more detail. The example behind V2 is in R11.
13. Row 13 from `height_bound_on_open` on a curve, with slope threshold $(2g-2)/\deg H$ and empty exceptional locus. The Astra sixteen-file report and its second round treat the row in more depth.

## 13. Epistemic buckets

### 13.1 LOAD-BEARING PROVED (exact computations and audited implications)

Each item names its verifier stage. None is a headline theorem of the manuscripts, and none verifies an import.

* **P1 [theorem | independent_audit | class]** In the order-two case the rules of ADC Theorem A hold in the two-point model: local bound by the power-mean inequality with increment exactly $\lambda/2$ at infinity, global bound by the product formula, equality on tight frames, and deficit tending to $2w\log2$ on the diagonal family. Stage B, 895 rows. Mutations 3 to 8 detected.
* **P2 [theorem | independent_audit | universal]** ATG Lemma 16.3 is correct as stated for number fields. It is false for the reducible order $T_m$. Stage D, 531 rows. Mutations 11 to 15 detected.
* **P3 [counterexample | independent_audit | instance]** At $r=67121$ the triple $(256,r^{32}-256,r^{32})$ has $c>\operatorname{rad}(abc)^{1+1/511}$. Exact. Stage F. Mutations 21 to 23 detected.
* **P4 [implication | independent_audit | instance]** If VOJ Theorem A holds for the degree-154 form with $\epsilon=1/16$ and prescribed constant $-60$ in the standard presentation, then its exceptional set contains every integer point with $2\le|r|\le188372349111934275660$, and a solver output in the standard chart has at least that many monomials. Exact. Stage P. Mutations 24 and 25 detected.
* **P5 [theorem | independent_audit | universal]** For every $n\ge0$ the Lean multiplier at $\epsilon=1/(n+1)$ exceeds `tower 3 (12n+90)`, and matching it is equivalent to $s^{50}\le4n+30$ up to rounding. Stage E. Mutations 17 and 18 detected. The inequality is also in the Wave 21 replan specifications and in the Astra report R9.
* **P6 [theorem | independent_audit | instance]** Citation facts at the pin: the 14 counts of §2; no reference from the November paper to a December manuscript; ABC and VOJ cite ADC only in Section A; EZP has 25 citations into Section H and no reference to its theorem in any style, and re-proves two of its assertions (EZP:8076, 8086, 8181, 8442); the Monodromy paper names the theorem on seven lines, three of them uses of the third assertion as a black box. Stages A and G. Mutations 30 to 32 detected.
* **P7 [theorem | independent_audit | instance]** Static facts about the Lean tree at the pin: five closures with the stated sizes and digests, no hard marker, seven comparator configurations with exactly three axioms, identical constants in challenge and solution, cited title absent from the release. Stage G. Mutations 27 and 28 detected. This is not kernel verification.
* **P8 [theorem | independent_audit | finite_test]** The matrix comparison holds over $\mathbb F_2[t]$ and $\mathbb F_3[t]$ on 60 matrices, and Frobenius triples violate the Mason bound for $p=3,5,7$. Stage C. Mutations 9 and 10 detected.
* **P9 [theorem | independent_audit | instance]** The archive is intact (digest, 41 files, 7,424 lines, one stub theorem per file), each of the 41 deciding lines of §9 is at the stated line, and no row is booked as implied by the printed theorems. Stage H. Mutations 26 and 29 detected.
* **P10 [theorem | independent_audit | universal]** The proof-search lemma of EZP (EZP:2310–2348) is a correct compactness argument. By reading. The Carbon cross-audit verified it as well.
* **P11 [implication | independent_audit | universal]** Bridge A1 to A3. `explicit_abc_bound` is the inequality of row 02 with `cutoff δ`, $T_4(50w+1)<\mathrm{cutoff}(e_n)<T_4(50w+2)$, row 02 is equivalent to $\mathrm{optimum}(e_n)\le T_3(12n+90)$ for all $n$ given `optimal_multiplier`, and no instance of EA at any exponent gives a bound as strong as the deciding inequality of any triple. The tolerance theorem gives the smaller multiplier of A1′. Stage T. Mutations 33, 37 and 39 detected. A3 uses the active-index reduction of the closure map, which R12 states with exact edges. A2 and the scalar form of A3 are in Intake 6 Batch D and R11. The smaller multiplier is also in Q1 of the quant-threshold report.
* **P12 [implication | independent_audit | class]** Bridge A4 and A5. Of the printed intercepts at the rational slice the import reaches only the first conjunct of row 01, and row 03 slope two from the index $2^{j_1}$ on. Rows 01 and 03 follow from three growth bounds on $\sigma(d,\epsilon)$. HA gives $\sigma<\infty$. Stage T. Mutations 34 to 36 and 40 detected.
* **P13 [equivalence | independent_audit | class]** Bridge V2. For fixed data and up to the dictionary of V1, the unbounded-degree half of `VojtaBothDegrees` is equivalent to UV with $C_u=O(u^{-B})$. The two inequalities of the proof are checked on a grid in stage T (floating point). Mutation 38 detected.

### 13.2 CONDITIONAL / PARTIAL / NUMERIC

* **C1** All five manuscripts are `DEPENDENCY_UNAUDITED`. Smallest gates: ATG Theorem 5.8 with the November paper; ADC Theorem A for order at least three and A.1(1)–(3); the Witt count ABC:1039–1100; VOJ Theorem A in every model its search needs; in EZP the uniform grid lemma (EZP:6842–7231), the seed profile (EZP:8076–8270), the availability theorem and Section T.
* **C2 [implication | unchecked | class]** Every bridge of §10 is relative to the imports. The imports are premises by policy. Nothing here verifies them, and no kernel replay was run.
* **C3 [implication | unchecked | class]** Row 31 (`SkolemPositivity`) follows from VOJ Theorem A by the closure map §S. I read §S1 and §S2. The dedicated Astra audit verified §S with one guard, and an Opus 5.5 audit has since verified it again. Row 27 is booked as closed under EV or TV by the Astra eleven-file report with a Carbon audit. I checked neither derivation.
* **C4 [implication | unchecked | class]** Bridge V1 and the reading of row 13 depend on a dictionary between the archive's own formalism of varieties and the scheme-theoretic interfaces. It is not written here. The Astra sixteen-file report has a prose version for row 39, which I did not check.
* **C5** The entries of §10.4 for rows 06, 11, 18, 32, 40 and 41 are cited from the closure map, from ledger rows and from the parallel Astra reports. I did not re-derive them.
* **C6 [implication | unchecked | class]** The uniformity analysis of §4.3 is an analysis of the statement of the transport theorem, not of its proof.
* **C7** The three calls of the third assertion in the Monodromy paper were not checked against F1–F8, M1–M7 and L1. The lemma-level calls of EZP into ADC Section H were located and not checked hypothesis by hypothesis.
* **C8** The sources of levels 2 and 3 in §5.1 were read off the displayed inequalities. I checked the line references, not the necessity of each step.
* **C9** The two-point model assumes that the direct-sum rule is the logarithm of a sum of exponentials. This agrees with the stated value of $D_S(q)$ (ADC:401–402).

### 13.3 HUNCHES & UNEXPLORED BRIDGES

* **Hunch 1.** The only ingredient of the abc argument that is specific to characteristic zero seems to be the Witt-vector count over large auxiliary primes. If so, the test of the construction is whether the fourth-moment bound $4/h_m$ has a function-field analogue that fails exactly on $p$-th powers. The separation idea is in the Astra audit (§2.3 there).
* **Hunch 2.** By R10 the printed count cannot make the Witt length sub-exponential in $1/\epsilon$. A different, weighted count with polynomial decay would give $T_3$ of a polynomial in $n$. That is the nearest this architecture can come to an archive-shaped constant, and it would reach the fixed-degree intercepts of rows 01 and 03 at degree one before it reaches row 02.
* **Hunch 3 (a guess).** In HA over the base field $\mathbb Q$ the constant may depend on the degree cap $b$ only through a count of embeddings, and so polynomially in $\log b$. If the authors' proof shows this, rows 01 and 03 follow in shape with free constants in $n$. Kill: one family of fields forcing a power of $b$.
* **Unexplored bridge.** The growth of $C_u$ in UV as $u\to0$. By V2 it decides the unbounded half of row 39 for a given exceptional set, and that half is a conjunct of the row.

### 13.4 FAILED / REFUTED / NEGATIVE REGISTER

* **N1, REFUTED as a method [counterexample | independent_audit | instance].** "The prescribed constant $-60$ turns VOJ Theorem A on the degree-154 form into a finite check or an explicit cutoff." The exceptional set necessarily contains at least $3.7\cdot10^{20}$ points. Scope: this form, the standard presentation, any constant $C\le-42$ (floor at least $8.2\cdot10^{12}$).
* **N2, BARRIER [theorem | independent_audit | class].** "The abc cutoff of the Lean or TeX proof can be tuned down to `tower 3 (12n+90)`." It needs $s^{50}\le4n+30$. Scope: this proof architecture. Not a lower bound for abc. R9 and R10 have the deeper analysis.
* **N3, REFUTED as a reading [theorem | independent_audit | instance].** "The transport theorem of ADC Section H, as stated, is the Hodge input of Family 383, so auditing it discharges EZP." No manuscript of Family 383 refers to it in any style. EZP re-proves its first and third assertions without the compactness hypothesis and for growing lists, and says that an asymptotic theorem without a rate cannot serve the computable bound (EZP:2396–2397). The theorem does bear on three calls in the Monodromy paper.
* **N4, REFUTED [counterexample | independent_audit | instance].** abc with constant one at exponent $1+1/511$ on the split family, at $r=67121$. This sharpens the existing OA-05 guard.
* **N5, REFUTED outside its scope [counterexample | independent_audit | class].** ATG Lemma 16.3 for reducible orders. The lemma itself is not affected.
* **N6, BARRIER [implication | independent_audit | class].** The matrix-level comparison as the carrier of abc. It holds over $\mathbb F_q[t]$, where abc fails.
* **N7, REFUTED as a plan [theorem | independent_audit | universal].** "Trusting the Lean abc theorem closes row 02, or removes triples from what is left of it." No instance of EA at any exponent gives a bound as strong as the deciding inequality of any triple (A3). The scalar form is the errata row `L4-R11-ABC-SCALAR`. The import does turn the inequality at each fixed index into a finite test, and in the shells from $2^{6400048}-8$ on it confines a failure. Scope: the EA interface as frozen at the pin.
* **N8, BARRIER [implication | independent_audit | class].** "Trusted HA and UV give the all-degree clauses of rows 01, 03 and 39." They give existence of the constants and a loss $d^u$ for every $u$. The clauses need printed constants, a polylogarithm in the degree, and $C_u=O(u^{-B})$. R11 has the same barrier (`L4-R11-U-COST`).

No claim of the five manuscripts is refuted.

### 13.5 DO-NOT-REDO & KILL CRITERIA

* Do not re-derive the two-point model, D1, the Pell family or the scalar-32 example. Three independent derivations are on record.
* Do not plan a finite check of the exceptional set of the degree-154 form for any constant $C\le-42$.
* Do not cite the transport theorem as covering EZP, abc or Vojta.
* Do not try to reach `tower 3 (12n+90)` by tuning the constants of this proof.
* Do not book row 02 as closed by the abc import, or as reduced in the triples left to handle. Do not book any of the ten named rows as closed by the imports. For rows 33 and 34 the slice that EA pays is in the Astra eleven-file report (§1.7 there).
* Do not quote `cutoff` as the best multiplier of the abc interface. The tolerance theorem at $\eta=1/(n+2)$ gives a smaller one (A1′, R11, Q1 of the quant-threshold report).
* Do not work on `VojtaBothDegrees` in order to close row 39. The row is equivalent to `vojtaExplicit`.
* Do not read HA over the base field $k$ for rows 01 and 03. Over $\mathbb Q$ the shape is exact.
* IF the interfaces are frozen for use in Lean THEN freeze `optimal_multiplier` and `primrec_optimum` together with `explicit_abc_bound`: they turn row 02 into one $\Pi_1$ sentence about a named primitive recursive function.
* IF a quantitative form of HA appears THEN compare it with the three bounds of A5 for rows 01 and 03, and at $d=1$ with $\log T_3(12n+90)$ for row 02. It closes a row only if it meets the bound at every index.
* IF the constants of UV are shown to be $O(u^{-B})$ THEN the unbounded half of row 39 follows up to the dictionary. IF for some datum every proper closed set forces faster growth THEN that half fails for the datum, and row 39 with it.
* IF a kernel replay of `EffectiveABC` is ever run and reports another axiom THEN withdraw the import and every bridge of §10.2.
* IF ADC A.1(1)–(3) fails THEN abc, VOJ Theorem A and EZP fall together, while VOJ Theorem 13.1 and EZP Sections 2–4 stand (Carbon audit).

## 14. Proposed row for `attacks/wave-20/ACTIVE_ERRATA.md`

Not applied. The file is tracked and this task may not edit it.

| Source commit / ID | Claim | Status | Correction | Evidence |
|---|---|---|---|---|
| `fable52_oai_382_383` | (i) The prescribed constant $-60$ on the degree-154 form gives a checkable exceptional set. (ii) The transport theorem of ADC Section H, as stated, is the Hodge input of Family 383. (iii) The abc cutoff can be tuned to `tower 3 (12n+90)`. (iv) Trusting the Lean abc theorem closes row 02 or removes triples from what is left of it. (v) Trusted HA and UV give the all-degree clauses of rows 01, 03, 39 | **REFUTED AS METHODS / BARRIER; 0 refutations of the manuscripts; 5 of 5 `DEPENDENCY_UNAUDITED`, carried as `[trusted_external_import]`; 0 of the 10 named rows closed** | (i) The exceptional set contains every integer $2\le\lvert r\rvert\le1.88\cdot10^{20}$. (ii) No manuscript of Family 383 refers to that theorem. EZP re-proves two assertions without compactness and for growing lists. Three calls are in the Monodromy paper. (iii) Needs $s^{50}\le4n+30$. (iv) $T_4(50w+1)<\mathrm{cutoff}<T_4(50w+2)$, $w=64000(n+3)$, the tolerance theorem gives `tower 4 (3200000 * n + 6400002)` for $n\ge1$, every triple lies below the multiplier of its deciding inequality, and no instance at another exponent is as strong (scalar form already in `L4-R11-ABC-SCALAR`). Row 02 is equivalent to $\mathrm{optimum}(e_n)\le T_3(12n+90)$ (already in Intake 6 Batch D and R11). (v) Rows 01 and 03 follow from three growth bounds on the least intercept $\sigma(d,\epsilon)$, and HA gives only $\sigma<\infty$. The unbounded half of row 39 is equivalent to $C_u=O(u^{-B})$. Reached: the redundant first conjunct of row 01 at degree one | Fable 5.2 referee of `openai/math@0a7d702b`, 3,759 AWS checks, 40 of 40 mutations |

## 15. Validation and disclosures

* **Verifier.** `attacks/checks/fable52_bedrock_w20_openai_math_382_383_check.py`, SHA-256 `ee34a2b8a3df714c2c9779c92d83b69c4309d656f27a5c28039c62d879660da9`. Final AWS run: 3,759 of 3,759 checks, 40 of 40 mutations detected, no stage skipped, exit 0. A local run without the manuscripts and the Lean repository gives 3,579 of 3,579 with stage A skipped and stage G reduced to its self-test. The verifier of the first version (SHA-256 `7f23dfc7e7d37becc1c20f4d654212331e2d223f3258352103898c52fc859372`, 3,316 checks, 38 mutations) had no row for the tolerance theorem.
* **Preflight.** Before publication `python3 -B tools/land_result.py --preflight` on this report and the verifier returned exit 0 with `privacy_hits: 0`, `whitespace_hits: 0` and a valid schema, and the inbox entry passed the wiki validator in a dry run. The digest of this file is fixed before the inbox entry exists, so the run on all three files is reported at hand-off.
* **Reading copies.** For reading I used byte-identical copies of six `build/main.tex` files (the five manuscripts and the Monodromy paper) and of the 41 archive files in a local scratch directory. Their digests equal those on the worker and in the tar (stages A and H).
* **Research context.** One query of the shared store at the start and one before the bridge section. The second surfaced the errata row `DS-02`, the Lean arrow `abcFields_statement_iff` and the row-18 ledger rows, all used in §10. Sweeps of the repository before sealing found the reports credited in rows 13 to 19 of §12. A further sweep after the first seal found R11 (row 20). A search of the tracked reports for the names of the imports at the start of the bridge work would have found it. The same search before this second version found the reports of rows 21 to 24, which landed after the first.
* **Line filter.** Internal reports, the errata file and the wiki were read through a filter that withholds lines mentioning protected test material. No such material was displayed, compared or reasoned about. A guard count on the verifier and on this report returns zero.
* **Not done.** No Lean build and no kernel replay. No line-by-line audit of the proofs of ADC Theorem A for order at least three, of A.1, of the transport theorem, of the Witt count, of VOJ Theorem A, or of EZP Sections L2, L6 and T. The calls in the Monodromy paper were not checked against the hypothesis list. The dictionaries of §10.3 and §10.4 were not written. The Szpiro rows 33 and 34 were not bridged here. Brox IR30 was not tested. Filters N2 and N3 were not tested. OA-09 was not re-derived. The parallel Astra reports were read in part and not checked.
* **Drift.** External pin unchanged. The internal branch moved from `7efd5b8` to `57c5dd7` during the task. Nothing in this report depends on files changed in between, apart from the credited reports of §12.
* **Publication.** The inbox entry was written by exclusive create after the validator's `entry` and `markdown` checks. I did not use `wiki/tools/submit_inbox.py`, because that helper deletes its own staging file and this task allows no file removal.
* **Superseded entry.** A first entry, `wiki/inbox/20261213-045301_fable52-w20_openai-math-382-383-audit_090a.md`, was published with the first version of this report. It carries the wrong sentence on the least statement (A1′), the slope-two threshold $j_0$ in place of $j_1$, no credit to R11, and the digest of that first version. The inbox is append-only, so it stays. The entry named in the completion record below supersedes it.
* **Digest slots.** In the completion records of this report and of the inbox entry, `report` and `inbox` each carry the SHA-256 of the respective file with its own two 64-digit fields set to zeros. The verifier digest is literal.

```yaml
completion_record:
  proved: "[theorem | independent_audit | class] matrix case of the adelic comparison (increment lambda/2 at infinity, product-formula global bound, equality on tight frames); [theorem | independent_audit | universal] ATG Lemma 16.3 correct for number fields and false for reducible orders; [counterexample | independent_audit | instance] the split triple at r=67121 violates abc with constant one at exponent 1+1/511; [implication | independent_audit | instance] VOJ Theorem A with prescribed constant -60 on the degree-154 form forces every integer 2<=|r|<=188372349111934275660 into the exceptional set; [theorem | independent_audit | universal] the Lean abc multiplier exceeds tower 3 (12n+90) for every n; [implication | independent_audit | universal] bridges relative to the trusted Lean interfaces: explicit_abc_bound is row 02 with cutoff, tower 4 (50w+1) < cutoff < tower 4 (50w+2) for w=64000(n+3), log_radical_bound at tolerance 1/(n+2) gives the smaller tower 4 (3200000n+6400002) for n>=1, row 02 iff optimum(1/(n+1)) <= tower 3 (12n+90) for all n, and no instance of the import at any exponent gives a bound as strong as the deciding inequality of any triple; [implication | independent_audit | class] the import reaches only the redundant first conjunct of AbcInequalityFields at degree one; rows 01 and 03 follow from three growth bounds on the least intercept sigma(d, eps); [equivalence | independent_audit | class] the unbounded half of VojtaBothDegrees iff C_u = O(u^-B) in the unbounded Vojta import. 3,759 AWS checks, 40 of 40 mutations detected. Credit: the substance of the abc bridges is in Intake 6 Batch D, Lane 4 R11 and R12, and Q1 of the quant-threshold report."
  open_assumptions: "All five manuscripts DEPENDENCY_UNAUDITED and carried as trusted_external_import by operator policy; every bridge is relative to the imports. Gates if the policy is lifted: ATG Theorem 5.8 with the November 24 paper; ADC Theorem A for order at least three and A.1(1)-(3); the Witt count ABC 1039-1100; VOJ Theorem A; EZP uniform grid lemma 6842-7231, seed profile 8076-8270, Section T. Unwritten dictionaries for the bounded-degree half of row 39 and for rows 06, 13, 40. Rows 06, 11, 18, 32, 40 and 41 cited from other reports; rows 31 and 27 are closed on paper by other seats and were not checked here. No kernel replay was run. Premises: [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.explicit_abc_bound] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.strict_cutoff] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.optimal_multiplier] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.primrec_optimum] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.truncated_height_inequality] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.height_bound_on_open] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.strong_bombieri_lang] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct] [trusted_external_import | openai/math@0a7d702b | OAI.AlgebraicGeometry.ZilberPink.Effective.computable_degree_bound] [trusted_external_import | openai/math@0a7d702b | OAI.AlgebraicGeometry.ZilberPink.Effective.computable_optimal_listing]."
  hunches: "(1) The Witt-vector count over large auxiliary primes looks like the only characteristic-zero-specific step of the abc argument. (2) Only a different, weighted count with polynomial decay in the Witt length could give tower 3 of a polynomial; it would reach the fixed-degree intercepts at degree one before row 02. (3) Guess: the constant of the higher-abc import over base field Q is polylogarithmic in the degree cap b; that would give rows 01 and 03 in shape. (4) The growth of C_u in the unbounded Vojta import decides the unbounded half of row 39."
  refuted: "As methods or plans, not as manuscript claims: (i) prescribed constant -60 as a route to a checkable exceptional set (forced set of at least 3.7e20 points); (ii) the transport theorem of ADC Section H as stated as the Hodge input of Family 383 (no reference in any style; EZP re-proves two assertions; three calls are in the Monodromy paper); (iii) tuning the abc cutoff to tower 3 (12n+90) (needs s^50<=4n+30); (iv) abc with constant one on the split family at exponent 1+1/511 (r=67121); (v) Lemma 16.3 for reducible orders; (vi) the matrix-level comparison as carrier of abc (holds over F_q[t]); (vii) trusting the Lean abc theorem closes row 02 or removes triples from what is left of it (no instance at any exponent is as strong as a deciding inequality); (viii) trusted higher-abc and unbounded Vojta give the all-degree clauses of rows 01, 03, 39 (existence and d^u only)."
  do_not_redo: "Do not re-derive the two-point model, D1, Pell or scalar-32 controls. Do not plan a finite check of the degree-154 exceptional set for C<=-42. Do not cite the transport theorem as covering EZP, abc or Vojta. Do not tune constants toward tower 3. Do not book row 02 or any of the ten named rows as closed by the imports; for rows 33 and 34 see the Astra eleven-file report. Row 39 is equivalent to its explicit clause, so do not work on VojtaBothDegrees to close it. Read the higher-abc import over base field Q, not over k. IF interfaces are frozen THEN include optimal_multiplier and primrec_optimum with explicit_abc_bound. IF a quantitative higher-abc appears THEN compare it with the three bounds on sigma for rows 01 and 03. IF C_u = O(u^-B) THEN the unbounded half of row 39 follows up to the dictionary; IF every proper closed set forces faster growth THEN row 39 fails for that datum. IF a kernel replay reports another axiom THEN withdraw the import and the abc bridges."
  gate_c_delta: "0/6 on the strict unconditional counter of the brief (Gate D in the ledger since 4abe889), unchanged. No movement of the trusted-import counter either (ledger: 1/6 anchors and 3/41 files on paper, none from this report)."
  research_leverage: "MEDIUM - converts the trusted-import policy into exact residuals for the named rows: the abc import is literally row 02 with a four-level cutoff and settles no deciding case; rows 01 and 03 reduce to growth bounds on one function; the unbounded Vojta clause is equivalent to a growth condition; the audit observations (transport theorem not called by Family 383, forced exceptional range, Lean source absent from the release) are preserved."
  audit_needed: "The bridge arguments A1′, A3 (uses the active-index reduction of the closure map), A5 and V2 by a second reader; the dictionary for the bounded-degree half of row 39; if the policy is lifted, kernel replay of EffectiveABC, EffectiveVojta and EffectiveZilberPink on Lean 4.34.1 and the EZP uniform grid lemma."
  next_attack: "Ask of the higher-abc proof one quantitative question: how its constant over base field Q depends on the degree cap b and on epsilon. With printed bounds of the shape in A5 it closes rows 01 and 03; at b=1 with three levels of slope 12 it closes row 02. Nothing in the frozen interfaces answers it."
  deliverables_sha256:
    report: "attacks/wave-20/fable52_bedrock_w20_hostile_audit_openai_math_382_383.md d670cf1db467cd596e12e8bdc6d4c68bda50beb0bd28d900132441569b209740"
    verifier: "attacks/checks/fable52_bedrock_w20_openai_math_382_383_check.py ee34a2b8a3df714c2c9779c92d83b69c4309d656f27a5c28039c62d879660da9"
    inbox: "wiki/inbox/20261213-051028_fable52-w20_openai-math-382-383-audit-r2_3d8a.md b553346e7cb763d9e0e6cbb6b8e7d42e59a846bbb4cbe7886dd4f86722096b48"
```
