# Fable 5.2 cross-family audit of the complete dyadic classification (`7d4212c`) and the blind `H1` scorecard

**Scope.** Stage 1 audits Astra's report and frozen solver for the complete $p=2$ classification of the logarithmic slope $\alpha_2$ of minimal elliptic curves over $\mathbf Q_2$. Stage 2 scores the frozen solver on the two sealed `H1` holdout curves against proofs made here from first principles. The two curves are called `H1-A` and `H1-B`, in the order of the ledger row. Their equations are not written in this report, in the verifier or in the wiki entry.

- **Official `H1` blind score: `2/2 EXACT PASS`.** On both curves the frozen solver's prediction equals the independently proved value in all 17 scored fields.
  - `H1-A`: Kodaira III, $v_2(\Delta_{\min})=4$, $f_2=3$, $\mathrm{Sw}_2=1$, $\alpha_{\rm st}=1/3$, $\alpha_2=1/2$, $\Delta_{\rm wild}=+1/12$, $(b_2,b_3)=(1/2,1)$, quadratic key of weight $3/2$, $e=2$, $a_V=1$, $D_{\log}=\bar O-\mathcal V$, class III-m1.
  - `H1-B`: Kodaira III, $v_2(\Delta_{\min})=8$, $f_2=7$, $\mathrm{Sw}_2=5$, $\alpha_{\rm st}=2/3$, $\alpha_2=9/8$, $\Delta_{\rm wild}=+1/24$, $(b_2,b_3)=(1/2,5/4)$, quadratic key of weight $19/8$, $e=8$, $a_V=9$, $D_{\log}=\bar O-9\mathcal V$, class III-m2.
  - Both curves have wild inertia $Q_8$ and inertia image $SL_2(\mathbf F_3)$. By the `635b263` criterion $d_0(E)=6$ for both.
- **Stage 1: 16 claims, 15 VERIFIED, 1 QUALIFIED, 0 REFUTED.** The 26 additive classes exhaust the minimal additive equations. Tables 1 and 2 are exact on every class. The spectrum of $\Delta_{\rm wild}$ is exactly $\{-1/3,-1/4,-1/6,-1/12,0,1/24,1/12,1/8\}$. The one QUALIFIED claim is the stabilization law $d_0(E)=6\iff G_{\rm wild}=Q_8$, whose proof was read and spot-checked but not re-derived.
- **Order of work.** Stage 1 was completed and its code frozen at 2026-12-11T21:00:34Z. The holdout row was read only after that, under the coordinating lead's Stage-2 authorization.
- **Verifier.** [`fable_audit_p2_complete_and_blind_h1_check.py`](../checks/fable_audit_p2_complete_and_blind_h1_check.py) passes all 13 stages in 27.9 s. `--selftest` rejects 248 of 248 mutation controls in 41.3 s. `--deep` passes in 156.0 s.

## 0. Custody, protocol and HEAD drift

[computed] Every pinned input matches its digest (stage `custody`). The solver blob is the same at the audited commit, at the pinned workspace HEAD and at the current HEAD.

| Input | Path | Bytes | SHA-256 | Pinned as |
|---|---|---:|---|---|
| Frozen solver | `attacks/checks/astra_w17_complete_dyadic_p2_check.py` | 36,358 | `bf1a7c18d6a9492e5eb099c76c445a8b415f655f606926f8e5b063554d71510e` | blob `15b03b25e2aa` at `7d4212c`, `225ece7` and HEAD |
| Companion report | `attacks/wave-17/astra_w17_complete_dyadic_p2_classification.md` | 32,094 | `fd06b2745f0be90179d489d5c657b430c3fc0272c4ec3e573c5d91e3efe8792e` | blob `8df036c8e2cc` at `7d4212c`, `225ece7` and HEAD |
| Statements-only archive | `attacks/wave-15r/statements_only.tar` | 346,624 | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` | untracked file on disk |
| Timestamp manifest | `timestamps/20261211T180456Z_9687d0e/manifest.txt` | 100,030 | `5e50c92483e4e9e0170e4658e74ca6d7ecdac17d0c6335a65287562673389fa2` | 777 rows; row 38 carries the solver digest, row 624 the report digest |
| Gate C ledger at the pin | `STRENGTH_LEDGER.md` | 14,319 | `a16da98fb81ba736f37cb24163740814f44b17dbb2ed2bab289c2df370bc0d24` | blob `5bf26cc0b36d` at `225ece7` and HEAD |
| Gate C ledger at the audited commit | `STRENGTH_LEDGER.md` at `7d4212c` | 10,761 | `8372b7a1576b517c37551d2f2f63213db348023d316ebf1f879ee668e6449b54` | blob `aa7c098e0358`, read from git |

- **Timestamp.** [computed] The DigiCert RFC 3161 token over the manifest validates with `openssl ts -verify` against a local bundle of 151 root certificates. Its time is 2026-12-11 18:04:56 GMT. The Sectigo token carries the same manifest imprint, but its certificate chain did not validate locally (`ess cert id not found`). The OpenTimestamps proof and the Software Heritage save request were still pending when read.
- **Timeline (UTC, 2026-12-11).** [read] 12:29:37, commit `208f74c` creates the ledger, which carries the two `H1` equations. 16:07:07, `7d4212c` adds the solver and its report. 18:03:49, `2590976` replaces the `H1` row by the frozen-solver receipt. 18:04:56, the RFC 3161 token is issued for the public export `9687d0e`. [computed] 21:00:34, the Stage-1 freeze receipt of this audit is written. 21:02:12, the first Stage-2 run returns 2/2.
- **Where the holdout row was read.** [read] The ledger at the pin and at HEAD no longer carries the equations. Its `H1` row holds the frozen-solver digest and the words "Sealed and unscored". The equations were read once from the ledger at the audited commit (blob `aa7c098e0358`, line 62). The same two equations stand in all three earlier ledger revisions that carry them (`208f74c`, `a15c693`, `726f75b`). The verifier loads them from that blob at run time and compares their digest with a recorded value.
- **What was visible with the equations.** [read] The row also carries the ledger's own Tate annotations (Kodaira symbol, $\nu$, $f$, $\mathrm{Sw}$) and the statement that both inertia images are $SL_2(\mathbf F_3)$. These were seen before the Stage-2 computation. The ledger holds no value of $\alpha_2$, of the pole weights or of the model for either curve.
- **Freeze.** [computed] The prover, the engines and all ten Stage-1 stages lie between two markers in the verifier. The SHA-256 of that region is `a86ef9b9642cc77bb9d629a83c8ca5f81470a119c0fb6ca7b9eec9fcb0df5f76` (97,598 bytes). It was recorded in the freeze receipt before the holdout row was read, and every run recomputes it. The freeze receipt has SHA-256 `4bc6651f63c574882523fb89ac861ca0f8fcfd4f4c1e6fafce642a1146f50e1b` and stays in session scratch.
- **Added after the freeze.** [derived] The holdout loader, the check of the ledger annotations, the scan of the frozen solver for the two curves, the finite algebra check of §4 and the two recorded digests. All of it lies outside the frozen region. None of it changes a Stage-1 verdict.
- **Rules kept.** [computed] No `lean`, `lake` or `leanchecker` command was run and `.lake` was not touched. Nothing was committed, pushed or deleted, and no tracked file was edited. The solver and the ledger were not modified: the solver digest is checked before and after the holdout replay. All Python ran as `uv run --offline --with sympy python3 -B`.
- **HEAD drift.** [computed] HEAD is `83a5284`, 9 commits past the pin `225ece7`. None of the 9 commits changes the solver, its report or the ledger. They are not adjudicated here.

## 1. Stage 1: verdicts on `7d4212c`

[computed] All verdicts below were fixed before the holdout row was read. Stage names refer to §7.

| ID | Source | Claim | Verdict | Stages | Evidence |
|---|---|---|---|---|---|
| S1-01 | [receipts](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L222-L234) | Digests of solver, report, archive and manifest; solver of 36,358 bytes and 929 lines | **VERIFIED** | `custody` | Table in §0. |
| S1-02 | brief | The solver was fixed in public at 2026-12-11T18:04:56Z | **VERIFIED** | `custody` | One valid RFC 3161 token over a manifest that lists the solver digest. The second token is unverified (List A7). |
| S1-03 | [solver](../checks/astra_w17_complete_dyadic_p2_check.py#L747) | The solver is driven by coefficients alone: no curve lookup, no $j$-invariant table, no trace of the holdout | **VERIFIED** | `anticheat`, `holdout` | §2.1. |
| S1-04 | [receipts](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L222-L234) | The frozen self-test receipts | **VERIFIED** | `replay` | All counts and the certificate digest `4e7fee4d…4138` reproduce. |
| S1-05 | [§2](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L66-L101) | The 26 classes exhaust every nonsingular minimal additive equation over $\mathbf Z_2$ | **VERIFIED** | `exhaustion` | Independent partition of measure exactly 1, with the unbounded tail closed by induction. §2.2. |
| S1-06 | [Table 1](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L28-L55) | $\nu$, $f$, $\mathrm{Sw}$ and $\alpha_{\rm st}$ on every class | **VERIFIED** | `exhaustion`, `differential`, `spectrum` | One $(\nu,12s)$ per class and Kodaira symbol; own Tate algorithm on 20,000 random equations (100,000 in deep mode), 0 mismatches. |
| S1-07 | [Table 1](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L28-L55) | $\alpha_2$, $(u,v)$, $h$ and $(e,a_V)$ on the 24 bounded classes | **VERIFIED** | `classes` | Upper bound in all ranks and matching divisorial lower bound on every class. §2.3. |
| S1-08 | [Table 2](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L57-L64) | The two unbounded $I_j^*$ families: $(\alpha_2,u,v)=(1,3/2,2)$ and $(3/2,2,5/2)$ for every index | **VERIFIED** | `classes`, `exhaustion`, `witnesses` | Class proofs hold for the whole mask. Invariants $\nu=j+8$, $v(c_4)=4$ and $\nu=j+10$, $v(c_4)=6$ by induction. Concrete proofs through $I_{12}^*$ and at $I_{40}^*$, $I_{41}^*$. |
| S1-09 | [theorem](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L3-L9) | The spectrum of $\Delta_{\rm wild}$ is exactly the eight listed values | **VERIFIED** | `spectrum`, `witnesses` | §2.4, with a concrete proved curve for every value. |
| S1-10 | [§5](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L177-L194) | On the 8 positive-excess classes every maximizing divisor needs the quadratic key; 4 further quadratic classes have zero excess | **VERIFIED** | `classes`, `spectrum` | 36 maximizer exclusions. §2.5. |
| S1-11 | [Table 1](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L28-L55) | For III*: excess $+1/12\iff\nu=10$ | **VERIFIED** | `spectrum` | III* has $\nu\in\{10,12,14,15\}$ with excess $1/12,1/8,1/24,0$. |
| S1-12 | [§5](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L177-L194) | One vertical prime: $D_{\log}=\bar O-e\alpha_2\mathcal V$ and the section ring in every degree | **VERIFIED** | `classes` | $e$, $a_V$ and the single determining valuation per class; ring identity re-derived. The normalization step is standard and was read (List A1). |
| S1-13 | [§5](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L177-L194) | Semistable profile $(0,0,0)$ | **VERIFIED** | `classes` | Two masks covering every non-additive integral equation. |
| S1-14 | [§6](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L196-L206) | Termination and the certificate interface | **VERIFIED** | `replay`, `differential`, `anticheat` | Exact rational inputs: 100,000 random equations in deep mode. Opaque residue oracles only through the frozen controls (List A5). |
| S1-15 | [List B](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L208-L214) | All 16 published unsealed rows agree | **VERIFIED** | `witnesses` | 16 of 16 reproduced by the hint-free prover in every field. |
| S1-16 | [`635b263`](../wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md#L65-L68) | $d_0(E)=6\iff G_{\rm wild}=Q_8$ | **QUALIFIED** | `inertia`, `d0_law_algebra` | The radical test and the census hold on 1,200 random curves (6,000 in deep mode) with 0 violations. The finite algebra of the quaternion theorem checks. The two implications were read, not re-derived. §4. |

## 2. How Stage 1 was checked

### 2.1 Custody of the solver and absence of lookups

[computed] The solver imports only the standard library and SymPy. The 28 functions reachable from its public entry point use no file, archive, network or environment access, and 8 calls give identical output with all such access denied. Its only rows of numeric literals are 3 control equations inside its self-test function `mutations` and 6 rows of selector bit depths inside `mask_scan`. Neither function is reachable from the entry point. There is no table keyed by a curve or by a $j$-invariant.

[computed] The 26 module-level rows of `CELLS` are the theorem itself: each row is a mask of 2-adic coefficient orders with the claimed $(\alpha_2,u,v)$ and key weight. They are keyed by orders, not by curves, and each row is proved here for its whole class in §2.3. On 200 random equations (1,000 in deep mode) the output is invariant under translation, odd-unit scaling, perturbation of distant binary digits and translation with odd denominators. All 26 classes occur among them.

[computed] After the unsealing a further scan became possible. Neither holdout equation occurs in any printed form in the solver or its report. None of the solver's 9 integer rows of length five is isomorphic over $\mathbf Q$ to a holdout curve. The same holds for the 101 fixture equations of this audit, which were chosen before the unsealing.

[read] Astra's own List A discloses that a general read of the strength ledger exposed the holdout identities during the run that produced the solver, and states that neither curve was supplied to the solver or evaluated. [List A of the audited report](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L216-L220) The ledger carried the equations from 12:29 UTC, before the solver was committed. The holdout therefore tests predictions that were fixed before any scoring. It does not test a solver written without sight of the curves. Two facts limit what that exposure could buy: the scan above, and the class-level proofs of §2.3, which cover every member of the two classes concerned.

### 2.2 Exhaustion

[computed] The audit does not replay the 69 selector boxes of the source. It builds its own partition. A translation by one of 8 residue patterns maps every additive equation bijectively onto the cylinder of equations with all five coefficients even. That cylinder is bisected digit by digit. On each box the coefficients are integer polynomials in five free 2-adic tails, so every order condition is decided for the whole box or forces a split. Each leaf lands in exactly one class or is nonminimal, and its class masks hold for every member.

[computed] With the unbounded loop cut at level 4, the partition has 56,431 nodes and 18,374 leaves of total measure $2043/2048$. The remaining $5/2048$ lies inside the double-root loop of the $I_j^*$ branch. In deep mode, cut at level 5, it has 657,031 nodes and 172,990 leaves of measure $8183/8192$, and $9/8192$ remains. The measures add to exactly 1. The Kodaira densities on the all-even cylinder are II $1/2$, III $1/4$, IV $1/8$, $I_0^*$ $1/16$, $I_1^*$ $1/64$, $I_2^*$ $1/128$, $I_3^*$ $1/256$, $I_{\ge4}^*$ $1/256$, IV* $1/64$, III* $1/128$, II* $1/256$ and nonminimal $1/256$.

[derived] The loop is closed by induction on its level $k$. Its state is $a_1=2A_1$, $a_2=2A_2$ with $A_2$ odd, $a_3=XA_3$, $a_4=2XA_4$, $a_6=X^2A_6$ with $X=2^k$. The first exit at $j=2k-3$ has orders $m=k$, $p\ge k+1$, $q\ge 2k$. The second exit at $j=2k-2$ has $m\ge k+1$, $p=k+1$, $q\ge 2k+1$. Otherwise a translation returns the state at level $k+1$. [computed] SymPy proves 26 facts of this induction for the frozen translation law and again for the textbook law. The exit invariants are $\nu=j+8$, $v(c_4)=4$ when $v(a_1)=1$ and $\nu=j+10$, $v(c_4)=6$ when $v(a_1)\ge2$. They hold at every star index $j\ge4$: at first exits from $j=3$ and $j=5$ on, at second exits from $j=2$ and $j=4$ on. The bisection covers the indices below the cut. The exit masks are those of star-l1 and star-deep for every $k\le400$.

[computed] The Tate step on a box is the frozen routine run on polynomial coefficients. It is checked against the audit's own Tate algorithm on one random member of 4,597 leaves (all 172,990 leaves in deep mode) and on 20,000 random equations (100,000 in deep mode), with 0 mismatches in Kodaira symbol, $\nu$, $f$ and class.

### 2.3 The tables: upper and lower bounds on each class

[derived] The frame is $z^2+(ld+m)z=d^3+nd^2+pd+q$ with derivation $Dd=U=2z+ld+m$, $Dz=V=3d^2+2nd+p-lz$ and key $H=d^2+(2nd+p)/3$. A valuation $w$ with $\rho(w)>\alpha\,w(2)$, or with a pole weight above the claim, forces a finite system of rational half-plane conditions on the values of $d$, $z$ and $H$. The system is homogeneous with rational coefficients, so solvability in some ordered abelian group is solvability over $\mathbf Q$. The upper bound therefore holds in every rank once each system is infeasible.

[computed] Feasibility is decided exactly by sampling every cell of the line arrangement. All 186 systems are infeasible, and the engine agrees with the frozen Fourier–Motzkin routine on 150 random systems (400 in deep mode). The underlying identities are checked symbolically. For the lower bound each class gets an explicit valuation: weighted Gauss on $d$, or augmented on $H$ for the 12 quadratic classes. On each of the 30 initial patterns the graded quadratic for $z$ is irreducible, so the prolongation to $K(E)$ is unique with value basis $(1,z)$, or $(1,d,z,dz)$ over $K(H)$. The exact gains of the generators then give $\rho(w)=\alpha$. Upper and lower bounds meet on all 26 classes, with the same $e$ and $a_V$ as the source.

[computed] Every claimed scalar of every class was moved by $\pm1/24$: all 180 altered claims are rejected.

### 2.4 The spectrum, with a concrete curve for every value

[computed] The 38 rows of class, Kodaira symbol and $\nu$ equal the frozen table, and the set of values of $\Delta_{\rm wild}=\alpha_2-\alpha_{\rm st}-\mathrm{Sw}_2/12$ over them is exactly the claimed set. Each curve below is proved from its coefficients alone by the hint-free prover: own Tate algorithm, a search over frames, an upper bound in all ranks and an explicit valuation attaining it. Coefficients are $(a_1,a_2,a_3,a_4,a_6)$.

| $\Delta_{\rm wild}$ | Curve | Class and Kodaira symbol | $\nu,f,\mathrm{Sw}$ | $\alpha_{\rm st}$ | $\alpha_2$ |
|---:|---|---|---|---:|---:|
| $-1/3$ | $(0,2,0,64,0)$ | star-deep, $I_8^*$ | 18, 6, 4 | $3/2$ | $3/2$ |
| $-1/4$ | $(0,2,32,0,0)$ | star-deep, $I_7^*$ | 17, 6, 4 | $17/12$ | $3/2$ |
| $-1/6$ | $(0,2,0,0,32)$ | star-deep, $I_6^*$ | 16, 6, 4 | $4/3$ | $3/2$ |
| $-1/6$ | $(0,-1,0,16,0)$ | star-l1, $I_4^*$ | 12, 4, 2 | $1$ | $1$ |
| $-1/12$ | $(0,-1,0,0,32)$ | star-l1, $I_3^*$ | 11, 4, 2 | $11/12$ | $1$ |
| $-1/12$ | $(0,2,16,0,0)$ | star-deep, $I_5^*$ | 15, 6, 4 | $5/4$ | $3/2$ |
| $0$ | $(0,0,0,0,-1)$ | II-m1, II | 4, 4, 2 | $1/3$ | $1/2$ |
| $1/24$ | $(0,0,0,2,2)$ | II-qL, II | 6, 6, 4 | $1/2$ | $7/8$ |
| $1/12$ | $(0,1,0,8,0)$ | IIIs-l1, III* | 10, 3, 1 | $5/6$ | $1$ |
| $1/8$ | $(0,0,0,-1,0)$ | III-l1, III | 6, 5, 3 | $1/2$ | $7/8$ |

[computed] In all, 56 such proofs (200 in deep mode) agree with the frozen solver in every field. They cover all 26 classes and all 8 values. The negative values occur only in the two $I_j^*$ families, where $\alpha_2$ stays at $1$ or $3/2$ while $\alpha_{\rm st}+\mathrm{Sw}_2/12$ grows with $\nu$ until the curve becomes potentially multiplicative.

### 2.5 Quadratic keys

[computed] On each of the 12 quadratic classes the scalar feasibility test is repeated with $\rho\ge\alpha$ on the three faces where the key is not used. All 36 systems are infeasible. So every maximizing valuation has $w(H)>2w(d)$ there. The 8 classes of positive excess are II-qL, III-m1, III-l1, III-m2, I2-m3, IIIs-l1, IIIs-m3 and IIIs-l2, and all 8 are quadratic. The four quadratic classes II-qH, III-deep, I2-deep and IIIs-deep have zero excess, so the converse fails.

## 3. Stage 2: official blind `H1` scorecard

> **Headline: `2/2 EXACT PASS`**

[computed] The solver digest `bf1a7c18…510e` was confirmed before and after the replay. For each curve the unmodified solver was run through its Python entry point and through its command line. The two outputs are identical, and the solver's own certificate replay accepts each of them. The prediction digest is the SHA-256 of the canonical JSON output. "Proved" is the result of the frozen Stage-1 prover on the same coefficients. It never reads the solver's output.

| Scored field | `H1-A` predicted | `H1-A` proved | `H1-B` predicted | `H1-B` proved | Match |
|---|---|---|---|---|---|
| Kodaira symbol | III | III | III | III | yes |
| $v_2(\Delta_{\min})$ | 4 | 4 | 8 | 8 | yes |
| $f_2$ | 3 | 3 | 7 | 7 | yes |
| $\mathrm{Sw}_2$ | 1 | 1 | 5 | 5 | yes |
| $s=\alpha_{\rm st}$ | 1/3 | 1/3 | 2/3 | 2/3 | yes |
| $\Delta_{\rm wild}$ | 1/12 | 1/12 | 1/24 | 1/24 | yes |
| $\alpha_2$ | 1/2 | 1/2 | 9/8 | 9/8 | yes |
| $b_2$ | 1/2 | 1/2 | 1/2 | 1/2 | yes |
| $b_3$ | 1 | 1 | 5/4 | 5/4 | yes |
| $e$ | 2 | 2 | 8 | 8 | yes |
| $a_V$ | 1 | 1 | 9 | 9 | yes |
| Key | `H` | `H` | `H` | `H` | yes |
| Key weight | 3/2 | 3/2 | 19/8 | 19/8 | yes |
| $D_{\log}$ | `O_bar - 1 V_vert` | `O_bar - 1 V_vert` | `O_bar - 9 V_vert` | `O_bar - 9 V_vert` | yes |
| One-prime model | `normalize P^1 over Z_2 in K(E) using T^2/2^3` | same | `normalize P^1 over Z_2 in K(E) using T^8/2^19` | same | yes |
| Basis | `1, d, z, d*z` | `1, d, z, d*z` | `1, d, z, d*z` | `1, d, z, d*z` | yes |
| Coefficient-class label | III-m1 | masks of III-m1 hold | III-m2 | masks of III-m2 hold | yes |
| **Exact pass** | | **17 of 17** | | **17 of 17** | |

[computed] The remaining predicted fields, recorded verbatim and not scored separately:

| Recorded field | `H1-A` | `H1-B` |
|---|---|---|
| Prediction digest | `d47d6424b73951c0f94912551a0926d5be5c17df0f10fd8b2eca5041ba40d900` | `d8e1de2aee274d84586c9a738e66de2296c6416d9d82b5eae33bb3845d290b9d` |
| Upper witness cover | `d, z, U, V, H` | `d, z, U, V, H` |
| Gain bounds of the cover | `1: 1/2, d: 1/2, z: 1/2, H: 1/2` | `1: 9/8, d: 7/4, z: 17/8, H: 17/8` |
| All-rank objectives; key exclusions | 12; 3 | 12; 3 |
| Upper proof | `upper(cell) excludes every scalar and generator violation` | the same |
| Lower valuation | `weighted Gauss on T, unique graded-irreducible prolongation` | the same |
| Lower initial quadratics | `[[[[2, 0]], [[1, 1]]], [[[2, 0]], [[1, 1], [4, 0]]]]` | `[[[], [[5, 0]]]]` |
| Lower generator gains | `1/2, 1/2, 1` | `3/2, 9/8, 9/8` |
| Input precision used | 16 bits | 16 bits |

[derived] The gain bounds are $wt(g)\,\alpha_2-w(g)$ at the determining valuation. For `H1-B` they read $2\alpha_2-b_2=7/4$, $3\alpha_2-b_3=17/8$ and $4\alpha_2-h=17/8$.

### 3.1 The independent proofs

[computed] **`H1-A`.** The audit's own Tate algorithm gives type III with two components, $\nu=4$ and $v_2(c_4)=4$. So $f=\nu+1-2=3$, $\mathrm{Sw}=1$ and $\alpha_{\rm st}=\min(4,12)/12=1/3$. The prover works in an integral frame with coefficient orders $(1,1,1,1,2)$, not in the solver's frame. All 12 upper systems are infeasible there, which gives $\alpha_2\le1/2$, $b_2\le1/2$ and $b_3\le1$ in every rank. The augmented valuation with $w(d)=1/2$, $w(H)=3/2$ and $w(z)=1$ has an irreducible graded quadratic, hence a unique prolongation, and exact gains $1/2,1/2,1$ on $d,z,H$. So $\rho(w)=1/2$ and $\alpha_2=1/2$ exactly. The value group is $\tfrac12\mathbf Z$, so $e=2$ and $a_V=e\alpha_2=1$. Then $\Delta_{\rm wild}=1/2-1/3-1/12=1/12$.

[computed] **`H1-B`.** Type III with two components, $\nu=8$ and $v_2(c_4)=5$. So $f=7$, $\mathrm{Sw}=5$ and $\alpha_{\rm st}=\min(8,15)/12=2/3$. The prover again works in its own frame, in which $v(a_3)=2$ and $v(a_4)=1$. All 12 upper systems are infeasible, which gives $\alpha_2\le9/8$, $b_2\le1/2$ and $b_3\le5/4$. The augmented valuation with $w(d)=1/2$, $w(H)=19/8$ and $w(z)=5/4$ has exact gains $3/2,9/8,9/8$. So $\alpha_2=9/8$ exactly. The value group is $\tfrac18\mathbf Z$, so $e=8$ and $a_V=9$. Then $\Delta_{\rm wild}=9/8-2/3-5/12=1/24$.

[computed] **Controls.** Moving any proved value of either curve by $\pm1/24$ is rejected (16 controls). Altering any one of 13 predicted fields of either curve turns its exact pass into a failure (26 controls). The ledger's Tate annotations for both curves are confirmed by the audit's Tate algorithm.

[derived] **What the score shows.** Both curves lie in classes whose whole cylinder was proved in Stage 1, before the unsealing. The score is thus the expected consequence of S1-05 and S1-07 for classes III-m1 and III-m2. The holdout adds an end-to-end test of the frozen file on two inputs fixed in advance. Both inputs are of Kodaira type III with a quadratic key and positive excess. The holdout does not exercise the negative-excess families, which rest on §2.4.

## 4. The stabilization dimension $d_0(E)$ on both `H1` curves

[read] Write $\delta_d=\alpha(E^d)-d\,\alpha_{\rm st}$ and let $d_0(E)$ be the least stabilization dimension of the source. Astra's commit `635b263` proves that $d_0(E)=6$ exactly when the wild inertia group is $Q_8$, that $d_0\le4$ for $C_2$ and $d_0\le5$ for $C_4$, and that $d_0=1$ in the tame, ordinary and potentially multiplicative cases. [Quaternion theorem](../wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md#L11) · [Criterion](../wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md#L65-L68) · [Radical test and shortcuts](../wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md#L71-L75)

| | `H1-A` | `H1-B` |
|---|---|---|
| Radical test: orders of the three resolvent quantities $c_4+12\zeta^iD$ in units of $2^{1/3}$ | 10, 10, 10 | 14, 14, 14 |
| Nonsquares among them over the maximal tame extension | all three (rank 2) | all three (rank 2) |
| $\mathrm{Sw}_2$ odd (forces nonabelian inertia) | yes, 1 | yes, 5 |
| $3\nmid\nu$ (tame inertia of order 3) | yes, $\nu=4$ | yes, $\nu=8$ |
| Wild inertia group | $Q_8$ | $Q_8$ |
| Inertia image $\Phi$ | $SL_2(\mathbf F_3)$ | $SL_2(\mathbf F_3)$ |
| $\delta_1=\alpha_2-\alpha_{\rm st}$ | $1/6$ | $11/24$ |
| $d_0(E)$ | **6** | **6** |

[computed] The wild group is $Q_8$ for both curves by two routes that do not share code: the radical test, run in $\mathbf Q_2(\zeta_3,2^{1/3})$, and the odd Swan conductor. With $3\nmid\nu$ the full image is $SL_2(\mathbf F_3)$, as the ledger annotation states. Both classes III-m1 and III-m2 are rows of the source census on which every member has $Q_8$, and all 376 random members sampled in deep mode agree.

[derived] **What is proved here and what is inherited.** The hypothesis $G_{\rm wild}=Q_8$ is proved here for both curves. So is $d_0\ge2$, since $\delta_1>0$. The exact value $d_0=6$ then follows from the `635b263` theorem, which this audit rates QUALIFIED (S1-16). Its proof constructs a divisorial test on $E^d$ of cost $d\,\alpha_{\rm st}+(6-d)t$, which was read and not re-derived. [computed] Its finite algebra was checked: over $\mathbf F_4$ the eight substitutions $X\mapsto X+c^2$, $Y\mapsto Y+cX+b$ with $b^2+b=c^6$ preserve $Y^2+Y=X^3$ and form a nonabelian group with one involution and six elements of order 4. They fix $U=k^4+k$ and $V=k^6+h^2+h$, and $hk^3$ has trace 1. The pole-weight count is $(4+6+3(d-2))-(6+4(d-2))=6-d$.

## 5. Gate C strength ledger (six anchors)

[derived] The anchors and benchmarks are those of the pinned ledger. [Gate C anchors](../../STRENGTH_LEDGER.md#L16-L21) The audited theorem is local and unconditional. It proves no anchor.

| Universal anchor | Benchmark | Arrow established by `7d4212c` | Audit status |
|---|---|---|---|
| **`ANCHOR-ABC`** | `ABC-QUAL-FREY` | None | No arrow claimed and none found. |
| **`ANCHOR-AXD`** | `AXD-DYADIC` | None. The benchmark concerns the modular degree on semistable curves, where the profile is $(0,0,0)$ | No arrow. The conductor exponent $f_2$ enters only through Ogg's formula. |
| **`ANCHOR-ERH`** | `ERH-F12-SIZE` | None | No arrow. |
| **`ANCHOR-ARTIN`** | `ARTIN-A5-PAIR` | None. The inertia images computed in §4 are local Galois data | No arrow to any holomorphy statement. |
| **`ANCHOR-DED`** | `DED-A5-RHO4` | None | No arrow. |
| **`ANCHOR-GEOM`** | `GEOM-INTERFACE` | `ZFC =>` the complete fixed-field dyadic genus-one local benchmark of `OBL-Z1-LATTICE`: $\alpha_2$, $b_2$, $b_3$ on all 26 additive classes, the semistable profile, and a one-prime $D_{\log}$ in every degree | **VERIFIED** as a local theorem (S1-05 to S1-13). With the pinned odd-prime theorem it gives the scalar classification over every $\mathbf Q_p$; that combination was not audited here. No global height inequality and no comparison with `InLogLattice` or the Zilber–Pink predicates is reached. |

[derived] **`OBL-Z1-LATTICE`, row `H1`.** The pinned ledger lists the holdout as sealed and unscored. This audit scores it `2/2 EXACT PASS`. The ledger was not edited; recording the score there is for the coordinating lead.

## 6. Dual list

### List A — technical uncertainties and edge cases

1. **Normal model.** The step from the determining valuation to the normal proper model with one vertical prime, and to the equality of section rings in every degree, uses normalization of $\mathbf P^1_{\mathbf Z_2}$ in $K(E)$ and excellence. It was read and re-derived on paper. The verifier checks $e$, $a_V$ and the value basis, not the scheme-theoretic statement. No kernel replay exists.
2. **Valuation lemma.** The lower bounds rest on the standard fact that an irreducible graded quadratic gives a unique prolongation with the stated value basis. The verifier checks irreducibility on every initial pattern. The lemma itself is not formalized.
3. **Shared route for the upper bound.** The reduction from a violating valuation to a system of half-planes was re-derived and re-implemented, but it is the same mathematical route as the source, with the same generators $d,z,U,V,H$. Only the decision engine differs. The independent evidence is the sandwich: explicit valuations attain every bound exactly.
4. **Tate step in the partition.** The box partition uses the frozen Tate routine on polynomial coefficients. It is cross-checked by the audit's own Tate algorithm on sampled members, not re-proved box by box. The loop cut is at level 4 by default and 5 in deep mode, and the induction is valid from those levels on.
5. **Nonrational inputs.** The prover takes exact rational coefficients. Inputs given by residue oracles are covered by the class-level proofs, which hold on whole cylinders, and by the frozen interface controls only.
6. **Stabilization law.** S1-16 is QUALIFIED. The value $d_0=6$ on both holdout curves is inherited from `635b263`. Only its hypothesis and $d_0\ge2$ are proved here.
7. **Timestamps.** One RFC 3161 token validates. The second did not validate locally, and the OpenTimestamps and Software Heritage receipts were pending. Whether the public export's history exposes the earlier ledger revisions was not checked.
8. **Blindness.** The solver's author saw the holdout identities (Astra's own disclosure), and the equations stood in the ledger before the solver was committed. The pre-registration fixes the predictions before scoring. It does not make the solver author-blind (§2.1).
9. **What this audit saw.** The ledger's Tate annotations and its inertia statement were displayed together with the equations, before the Stage-2 computation. The scored fields $\alpha_2$, $\Delta_{\rm wild}$, $b_2$, $b_3$, $e$, $a_V$ and the model have no value in the ledger.
10. **Holdout coverage.** Both curves are of type III with a quadratic key. The holdout exercises two of the 26 classes and two of the eight spectrum values.
11. **Non-unique maximizers.** On I0-l1 and IIs-l1 a whole segment of valuations attains $\alpha_2$. There the lower test alone does not reject a pole weight raised by $1/24$; the upper pole objectives do. Exactness of $(b_2,b_3)$ on those classes rests on the upper side.
12. **Wild inertia at finite precision.** The radical test computes square classes in $\mathbf Q_2(\zeta_3,2^{1/3})$ to finite 2-adic precision. It is checked against the census, the odd-Swan law and the $j=0$ and $j=1728$ twists, not against an independent implementation.
13. **Literal rows in the solver.** The 3 control equations and 6 selector rows of §2.1 are legitimate but are literals. They are unreachable from the entry point.
14. **Dependence on git history.** Stage 2 of the verifier needs the ledger blob `aa7c098e0358` from the repository history. `--stage1-only` runs without it.
15. **HEAD drift.** The workspace moved 9 commits during the audit. The three audited blobs did not change.

### List B — high-impact load-bearing certified claims

1. **Exhaustion.** The 26 classes cover every nonsingular minimal additive Weierstrass equation over $\mathbf Z_2$: an independent partition has measure exactly 1, and the unbounded $I_j^*$ loop closes by a symbolic induction. No cylinder is missed.
2. **Exact tables.** On every class $\alpha_2$, $b_2$ and $b_3$ are exact: 186 upper exclusions valid in every ordered value group meet explicit divisorial valuations on all 30 initial patterns. All 180 claims altered by $1/24$ are rejected.
3. **Exact spectrum.** $\Delta_{\rm wild}\in\{-1/3,-1/4,-1/6,-1/12,0,1/24,1/12,1/8\}$, with a concrete curve proved from first principles for each value, including the four negative ones.
4. **Quadratic keys.** On the 8 positive-excess classes every maximizing valuation needs the quadratic key (36 exclusions). Four quadratic classes have zero excess. For III*, the excess is $+1/12$ exactly when $\nu=10$.
5. **One vertical prime.** Each class has a single determining valuation with multiplicity $e$ and coefficient $a_V=e\alpha_2$, giving $D_{\log}=\bar O-a_V\mathcal V$. The semistable profile is $(0,0,0)$.
6. **The frozen solver is coefficient-driven.** Digest `bf1a7c18…510e`, timestamped 2026-12-11T18:04:56Z. No curve lookup, no file access on the scored path, no trace of either holdout curve. On 100,000 random equations it agrees with an independent Tate algorithm, and on 200 with independent proofs of every field.
7. **`H1` score `2/2 EXACT PASS`.** `H1-A`: III, $\nu=4$, $f=3$, $\mathrm{Sw}=1$, $\alpha_{\rm st}=1/3$, $\alpha_2=1/2$, $\Delta_{\rm wild}=1/12$, $(b_2,b_3)=(1/2,1)$, $e=2$, $a_V=1$. `H1-B`: III, $\nu=8$, $f=7$, $\mathrm{Sw}=5$, $\alpha_{\rm st}=2/3$, $\alpha_2=9/8$, $\Delta_{\rm wild}=1/24$, $(b_2,b_3)=(1/2,5/4)$, $e=8$, $a_V=9$.
8. **Inertia of the holdout curves.** Both have wild inertia $Q_8$ and inertia image $SL_2(\mathbf F_3)$, by the radical test and by the odd Swan conductor.

## 7. Verifier stages

[computed] Times are from one run of the final build on the audit machine. The frozen region is identical in all runs.

| Stage | What it establishes | Default (s) | Deep (s) |
|---|---|---:|---:|
| `custody` | Digests, manifest rows, git blobs, HEAD drift | 0.06 | 0.06 |
| `replay` | Frozen self-test receipts and certificate digest | 0.96 | 0.96 |
| `anticheat` | Static inventory, denied file access, metamorphic invariance | 0.41 | 1.93 |
| `engines` | Known conductors, arrangement engine against Fourier–Motzkin, identities | 0.09 | 0.20 |
| `differential` | Own Tate algorithm against the solver on random equations | 1.03 | 5.03 |
| `exhaustion` | Box partition, measures, induction on the loop | 7.74 | 99.98 |
| `classes` | Upper and lower bound on each of the 26 classes and the 2 semistable masks | 2.01 | 2.01 |
| `spectrum` | Rows, spectrum, positive classes, III* criterion | 0.01 | 0.01 |
| `witnesses` | Hint-free proofs, 16 published rows | 12.73 | 40.99 |
| `inertia` | Radical test against the census and the benchmarks | 1.76 | 3.84 |
| `d0_law_algebra` | Finite algebra of the quaternion theorem | 0.00 | 0.00 |
| `holdout` | Frozen replay on both curves, independent proofs, annotations, solver scan | 1.03 | 1.00 |
| `privacy` | Private-path patterns and holdout equations in the three deliverables | 0.00 | 0.00 |
| **Total** | | **27.9** | **156.0** |

[computed] `--selftest` adds 13.0 s and rejects 248 of 248 controls: 4 corrupted custody digests; a planted answer table, equation row, file read and marker in a copy of the solver; 3 corrupted spectrum claims; 180 altered class claims; a removed class, a relaxed mask, a wrong translation law and an omitted key; 8 altered witness claims; 26 corrupted holdout predictions; 16 altered holdout values; and controls of the privacy scan, the frozen-region digest and the stabilization algebra. The digest of the mathematical record of a default run is `7762a2c6995edb25b6978952b381ccd88ac54a3cff00e8e1961df9511c15dfb8`.

## 8. Reproduction

~~~sh
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_p2_complete_and_blind_h1_check.py
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_p2_complete_and_blind_h1_check.py --selftest
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_p2_complete_and_blind_h1_check.py --deep
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_p2_complete_and_blind_h1_check.py --stage1-only
~~~

[computed] The first three commands read the holdout equations from the repository history and print the scorecard. The last one runs the classification audit alone and does not open the ledger. `--json FILE` writes the complete record.
