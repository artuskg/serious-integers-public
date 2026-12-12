# Wave 20 external-research audit (Fable 5.2 max): Dexter's jet transfer, the Brox delta since `a8adec0`, Lui's q-integer sandbox and Elura's Z3 scripts

**Date:** 2026-12-12. **Role:** independent hostile audit of four public repositories at pinned commits, for Stage B, Wave 20. Dispatched at our commit `0ff3957`; frozen at head `e359abf`.

**Verifier:** [`attacks/checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py), SHA-256 `6bc2ce13051b344edc7b1589e3c521d518675293c4aa4dc0f8087af27935be8d`, 2,296 lines. Final run on a remote Linux CPU host: **823 checks pass, 0 fail, 75 planted mutations caught, 0 missed, 0 skipped**.

**Rules followed:** *research governance* *(private archive)* and the [lane completion schema](../../tools/LANE_COMPLETION_SCHEMA.md). Gate C and research leverage are reported separately.

| Repository (author) | Pinned commit | Git tree | Files |
|---|---|---|---:|
| [`cole-dexter/absolute-shtuka`][dx] (Cole Dexter) | `8592013ab8c487141ec169e5a56f1f6f064f9534` | `7400b749dd1031722cd6b23151129dc779474def` | 443 |
| [`JoseBrox/Absolute-shtukas-reverse-engineering`][bx] (José Brox) | `a26553bc902baaeecc984869e18ca43cecc0be38` | `c6a8925da5b1642e0a599bc5cd8ae85872472a24` | 457 |
| [`chrisjlui27/absolute-shtuka-lean`][lu] (Chris J. Lui) | `d4c56c8c7ca16f3889adf93574dc9371fd18a322` | `796ede88cb6343dfb198f22b36a5faa864cd2915` | 9 |
| [`elura172/absolute-shtukas`][el] (Elura172) | `119f5db6a45cedb3b10fa32429a0b4dce2e9fd51` | `e7e0efc06ad01c666a22a1e633807c306b1ce556` | 11 |

## Outcome

**Verdict key.** VERIFIED: recomputed or re-derived by this audit, or compiled here with the kernel's axiom list inspected. QUALIFIED: correct in the part checked, with a stated limit. REFUTED: false as written. UNVERIFIED: read, not checked.

| Target | Claims | VERIFIED | QUALIFIED | REFUTED | UNVERIFIED |
|---|---:|---:|---:|---:|---:|
| Dexter (§2) | 15 | 10 | 4 | 0 | 1 |
| Brox: delta since `a8adec0` and the H line behind it (§3) | 16 | 10 | 3 | 0 | 3 |
| Lui (§4) | 7 | 6 | 1 | 0 | 0 |
| Elura172 (§5) | 11 | 4 | 3 | 3 | 1 |
| **Total** | **49** | **30** | **11** | **3** | **5** |

**Gate C: 0/6.** No repository proves, refutes or reduces a universal anchor. Dexter, Brox and Lui say so themselves. None of `OBL-THETA-ABS`, `OBL-PET-REP` and `OBL-BOOKER-LAGUERRE` moves, and `K_qual = 21`, `K_exact = 28` are unchanged.

**Dexter (primary target).** The object is standard: $p$-typical arithmetic jet spaces of an elliptic curve over $\mathbf Z_{(p)}$, at good primes $p\ge5$. The classification of pointed maps $J_1E\to J_mE$ is a credible theorem. Its algebra is machine-checked by the author and recomputed here; its geometry is a paper argument, as he states. The least Frobenius-transfer multiplier is $p^{m-1}$ for every curve, every good prime and every point. The radical it returns is therefore the product of whichever primes were selected. All arithmetic sits in the mark test, which is the $p$-adic depth of $[\#E(\mathbf F_p)]A$. This is a re-encoding of valuation and not a mechanism, and the author says the same. Nothing archimedean enters. The construction is consistent with our carrier classification (B511), reproduces our norm-against-discriminant wall, and gives no step toward `OBL-THETA-ABS`.

**Brox.** The delta on `main` is one documentation commit. The mathematics it points to is on his H branch, which I audited at the commit of the H06 reply. The implication from the Milestone 2 lower size bound to a conductor–height inequality is one line and non-circular, with constant $C-\log2\pi$. On Frey curves it is his AHE5, and for any $\delta<2$ it would give polynomial abc. The hypothesis is strictly stronger than the conclusion: it adds the term $\log(1/d_E)$, where $d_E$ is a period-dependent distance with no lower bound on offer. His certified census of negative sizes on the semistable Frey grid is correct. An independent implementation reproduces every count up to height $2^{20}$ (20,888,283,851 triples, 891 with an interior lift, 267 of negative size, the same unique minimum $-7.2686$), and an exhaustive scan agrees up to $2^{15}$. Of the 267 negative sizes, 240 are negative only because $d_E$ is small. I extended the exact decision to height $2^{24}$ and evaluated twelve high-quality triples beyond it, where the size falls to $-10.63$. These are finite data and refute nothing, because the constant is free.

**Lui.** The Lean development is sound: it compiles and uses the three standard axioms only. The conditional abc theorem has no content for derivations (its hypotheses force $c^{1-\varepsilon}\le2K$) and restates its conclusion for additive maps. His no-go theorem is correct and sharp. The open question in his README has a negative answer: no nonzero derivation into $\mathbf Z[[q-1]]$, hence none into the Habiro ring, kills $\Phi_{p^2}$ to first order for infinitely many primes. The internal review reached the same answer by a different route.

**Elura172.** The nine Z3 scripts replay. Each is a quantifier-free statement about at most 18 scalars under hand-written axioms. The descriptions "9 universal formal proofs", "machine-verified candidate theory" and "zero unverified axioms" are refuted as descriptions. Theorem 1 is applied to the positive rationals under multiplication, which are not a divisible monoid, and its vertical-leg corollary fails there. The Z3 check of that theorem passes all the same, because the false step is in a docstring and not in the formula. One printed resultant has the wrong sign, and the printed list of supersingular primes omits 2. The level-11 numerics are correct. No geometric or Arakelov mechanism is formalised.

**Concurrent internal review.** While this audit ran, an internal review of the same repositories was committed under `history/external-mining-20261212/` (after dispatch). I compared my draft with it before freezing. It had three Elura172 findings that my draft lacked or had wrong; I re-verified all three and credit them in §5. On Dexter's radical, the Habiro question, the resultant sign and the reading of AHE5 the two reviews agree independently. §1 has the comparison.

**What transfers to our programme.**

1. An exact dictionary (§3.4): $e^{s(U_E)}=4\pi N\,d_E\,\delta_f$ on the optimal semistable curve, where $\delta_f$ is the primal Petersson minimum of `OBL-PET-REP` in its corrected form, and $\alpha_E=-b_2/12-G_2^\ast(\Lambda_E)$ is the weight-two Eisenstein number of the Néron lattice. Milestone 2 at $\delta$ implies the first clause of `OBL-PET-REP` at $\epsilon=\delta/(2-\delta)$; the converse fails. Brox's BN-07 is that clause plus a separation statement for $d_E$.
2. An exact finite decision procedure for negative sizes on the Frey locus (§3.5). It is Brox's (AHE14), it is verified here, and it costs seconds up to height $2^{20}$. It is a ready test bench for any repulsion statement about $d_E$ or $\delta_f$ on Frey curves.
3. A no-go (§4.3): the Habiro ring supports no derivation that truncates at infinitely many primes. Two independent proofs now exist.
4. Brox's AP192 (§3.8): an exact Kummer order at every contact depth, which sharpens a two-sided statement of our Wave 18 audit.
5. Dexter's mark test (§2.3) as a canonical test for higher unramified contact that needs no torsion probe, and his tower example as an independent copy of our depth-$n$ wall.
6. Negative data: the transfer formulas fail at every conductor prime tested (§2.4).

Sections: [1 custody and method](#1-custody-method-and-limits) · [2 Dexter](#2-target-1-dexter) · [3 Brox](#3-target-2-brox) · [4 Lui](#4-target-3a-lui) · [5 Elura172](#5-target-3b-elura172) · [6 cross-map](#6-cross-map-to-the-three-obligations) · [7 Gate C](#7-gate-c-verdict-06) · [8 Lists B and A](#8-dual-list) · [9 verifier](#9-verifier-and-run-receipts) · [10 attribution and disclosures](#10-attribution-and-disclosures) · [11 completion record](#11-completion-record)

## 1. Custody, method and limits

**Custody.** Each repository was cloned bare on the remote host and read with object-level commands only. The verifier's [`custody` stage](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L2054-L2090) checks the four commit and tree hashes, the file counts, the SHA-256 of ten key files ([`BLOBS`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L56-L67)) and the four branch pins of Brox's specialist replies. Every GitHub link in this report is a permalink at one of those commits. All of them were checked against the clones for path and line range.

**Method.** Each claim was read at its pinned line, then either re-derived on paper, recomputed with independent code, or replayed with the author's own artifact. Independent code shares nothing with the audited scripts, with one stated exception: the `elura_z3` stage loads the pinned Z3 file in order to minimise its axiom sets. Every stage plants mutations that the checks must reject.

**Replays of the authors' artifacts.**

| Artifact | Result |
|---|---|
| Lui, `lake build` on Lean 4.36.0 with Mathlib v4.36.0 | Build completed, 5,880 jobs. `Check.lean` lists 13 theorems on `propext`, `Classical.choice`, `Quot.sound`. |
| Lui, kernel walk over both modules | 48 kernel constants: 42 theorems, 6 definitions, 0 local axioms, no non-standard axiom. Planted `sorry`, axiom and `native_decide` controls are flagged by the same walker. |
| Dexter, 33 Lean files on Lean 4.24.0 with Mathlib v4.24.0 | 33 of 33 compile with warnings as errors. The kernel walk finds 712 constants of the project, 596 of them theorems, on the standard axioms only. Compiler-generated auxiliaries are included in these counts; a source census gives 277 theorem or lemma declarations. |
| Dexter, 55 `scripts/check_*.py` | 55 of 55 exit 0. |
| Dexter, 27 PARI/GP scripts | 27 of 27 exit 0. |
| Elura172, `proofs_z3/verify_theorems.py` | 9 of 9 pass with Z3 5.5.0. The README names Z3 4.15.4. |
| Elura172, four `src/*.py` | 4 of 4 exit 0. `moduli_admissibility.py` prints the supersingular list `[2, 19, 29, 199]` and passes its functional-equation test. |

**Not run.** Dexter's 12 `verify_*.py` (nine need Sage; three need a browser or files that are not in the repository), his driver `check_all.py` (its 55 members were run one by one) and his 51 JavaScript tests. Brox's 30 JavaScript files, his `check_grid.py` and his interval certifier; the results of the last two were recomputed independently in double precision. Elura172's Rust experiment. No proof assistant was run on any statement of this audit; the audit's own derivations are at paper level, by one reviewer.

**Differences between the brief and the repositories.**

- The Brox delta `a8adec0..a26553b` is [one commit][bx-cmp] of 2026-12-12 touching three files: `BOTTLENECKS.md` (+152), `INDEPENDENT_RESEARCH.md` (+85) and `README.md` (+2). The arithmetic Hodge extension, its Milestone 1 and checkpoint CP-082 were already in `a8adec0`, which [our Wave 18 audit](../wave-18/astra_w18_josebrox_a8adec0_audit.md#L132-L155) covers.
- The specialist reports A45, C39, E27 and H06 are replies on other branches. They are not in the tree of `a26553b`; the register pins them by commit and so does this report.
- The tree of `a26553b` holds AHE0 to AHE2 only. The H branch at the commit of the H06 reply, `fe71dd9`, holds AHE0 to AHE33. BN-07 cites results of that line, so §3 audits the parts that bear on Milestone 2 and names them.
- A later draft pull request of Brox is recorded in *our watchlist* *(private archive)*. It is outside the pins and outside this audit.
- Dexter's tree has 443 files.
- The audited internal report on the carrier classification is [`astra63_w20_audit_w20_big1_turn1_and_frobenius_iff.md`](astra63_w20_audit_w20_big1_turn1_and_frobenius_iff.md#L56-L61).

**Comparison with the concurrent internal review.** The review is a set of notes for the next strategy round. It worked from source inspection and small reconstructions, without a Lean toolchain or PARI/GP, as it states. The table lists every point where the two reviews overlap.

| Topic | Internal note | This audit | Relation |
|---|---|---|---|
| Dexter: classification, several primes, radical "of the chosen set" | *DEXTER L40–L50* *(private archive)* | §2.2, §2.3 | Agree. The note has a paper proof with a differential shortcut. This audit adds the recomputation and the depth law. |
| Dexter: the pair 163 and 181 "checks the pair only" | *DEXTER L77* *(private archive)* | §2.4 | Agree. |
| Dexter: no element for `OBL-THETA-ABS` | *DEXTER L207–L212* *(private archive)* | §2.5 | Agree. |
| Lean status of Dexter and Lui | *DEXTER L218* *(private archive)*, *CONSTRUCTIONS L11–L16* *(private archive)*: source census | §1 | This audit compiled both and walked the kernel constants. |
| Lui: exact image of $W$ over additive maps; unrestricted equivalence | *CONSTRUCTIONS L34–L54* *(private archive)*, *L70* *(private archive)*, derived there | §4.2 | Consistent with §4.2. Not audited here. |
| Lui: the Habiro question | *CONSTRUCTIONS L72* *(private archive)*, by Habiro's evaluation theorem | §4.3, by reduction modulo $p$ in $\mathbf Z[[q-1]]$ | Same answer, independent proofs. |
| Elura172: Theorem 1 and the non-divisible monoid | *CONSTRUCTIONS L125* *(private archive)* | §5.2, E11 | Taken from the note and re-verified. |
| Elura172: sign of the resultant | *CONSTRUCTIONS L137* *(private archive)* | §5.2, E6 | Agree, found independently. |
| Elura172: the nine encodings | *CONSTRUCTIONS L141–L153* *(private archive)*, reduced reconstructions | §5.1: upstream file replayed, minimal cores | Agree. |
| Elura172: the prime 2; the functional-equation test | *CONSTRUCTIONS L155* *(private archive)* | §5.2, E8, E9 | Taken from the note. My draft had both wrong. Re-verified. |
| Brox: AHE5 and its consequence; AHE30 to AHE33 | *BROX L150–L152* *(private archive)* | §3.3, §3.8 | Agree. This audit adds (3.1) to (3.3) and the replication and extension of the census. |
| Brox: a dyadic extension of AP192 | *BROX L162–L174* *(private archive)* | none | Not audited here. |

The audit of that hand-off in `f2965f2` has a [verdict table](astra63_w20_lane4_r2_exceptional_b_r8_depth4_and_48342cf_audit.md#L205-L213) on other files of the directory. It gives no verdict on the lines cited above. Rows marked "agree" are two independent readings; they are not an audit of the note.

## 2. Target 1: Dexter

### 2.1 The object and its hypotheses

Dexter works with the $p$-typical arithmetic jet spaces $J_mX(A)=X(W_m(A))$ in the conventions of Borger and of Buium–Simanca, indexed from zero, so that $J_0E=E$ and $J_mE$ has $m+1$ ghost components ([conventions][dx-witt]). The curve is any elliptic curve $E/\mathbf Q$ with good reduction at a prime $p\ge5$, and the base is $\mathbf Z_{(p)}$ ([hypotheses][jt13]). He notes that the base matters, since a completion could admit more maps. No $\delta$-ring structure is used beyond the unique one on the base.

Put $a=p+1-\#E(\mathbf F_p)$ and $R=\mathbf Z[u]/(u^2-au+p)$ with $v=a-u$, so $uv=p$. Here $u$ acts as Frobenius and $v$ as Verschiebung on the special fibre. Write $\rho$ for truncation and $F$ for the Witt Frobenius; they keep the first and the last ghost blocks.

### 2.2 The classification (1)

**Statement** ([JET-TRANSFER (1)][jt20]). Pointed scheme maps $J_1E\to J_mE$ over $\mathbf Z_{(p)}$ correspond to $A\in v^{m-1}R$. The map with parameter $A$ has ghost rows $c_i+d_iu=u^iA$ and outputs $Q_i=[c_i]P_0+[d_i]P_1$ for $0\le i\le m$.

**Necessity** ([proof][jt32]). Generically a pointed map $E^2\to E^{m+1}$ is a homomorphism by rigidity, and $\operatorname{End}_{\mathbf Q}E=\mathbf Z$ makes the ghost rows integral. The Frobenius relations on the special fibre force $c_{i+1}=-pd_i$ and $d_{i+1}=c_i+ad_i$. A test jet over the $p$-adic completion of $\mathbf Z_p[X]$ with $\sigma X=X^p$, $P_0=O$ and $P_1=\exp_E(pX)$ then forces $p^i\mid u^iA$, which is $A\in v^iR$. Each step is standard. I found no gap, and I did not re-derive the scheme-theoretic steps (extension by flatness, surjectivity of the first projection).

**Sufficiency.** For $A\in v^{m-1}R$ the rows $i,i+1$ are divisible by $p^i$, and the ghost criterion holds on completed flat charts. The passage from charts to a map over $\mathbf Z_{(p)}$ is two sentences: triangular inversion is regular, and generic agreement gives uniqueness and gluing. This is a sketch.

**What was checked here.**

- Row algebra, [`dexter_rows`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L308-L398): on 11a1 and 37a1 at $p=5,7,13,17,19$ and $m\le6$ (60 cases), row $i$ of $A=v^{m-1}$ equals $p^iv^{m-1-i}$ and the last pair is $p^{m-1}(1,0)$, $p^{m-1}(0,1)$. On integer boxes, divisibility of all rows is equivalent to $A\in v^{m-1}R$. Planted errors (one power of $v$ too few, a wrong trace) are rejected.
- Ghost criterion on actual points, [`dexter_ghost`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L404-L507): for 144 sampled jets over $\mathbf Z_p$ (11a1, 37a1; $p=5,7,13$; $m=1,2,3$; $A\in v^{m-1}R$) the outputs satisfy $Q_{i+1}\equiv Q_i \bmod p^{i+1}$, computed with a complete addition law modulo $p^{m+3}$. With $A=v^{m-2}$, or with a wrong trace, some sample violates the criterion in each of the 10 generic cells.
- Limit of that test. Over $\mathbf Z_p$ the Frobenius lift is the identity, so the test sees only the constant-Frobenius slice. At 11a1 and $p=5$ (anomalous, with a rational 5-torsion point) it cannot detect that $v^{m-2}$ is not a transfer. Necessity needs Dexter's test ring with $\sigma X=X^p$.
- Formal part: his [`JetTransfer.lean`][dx-lean] compiles and proves the row divisibility algebra, as [he describes][jt67].

**Verdict: QUALIFIED.** The algebraic core is verified twice. The geometric inputs are paper arguments; in his words, "The geometric inputs to (1) remain paper arguments."

### 2.3 The multiplier, the radical and the mark

**The multiplier.** Let $s_m$ be the map with $A=v^{m-1}$. Then $F^{m-1}s_m=[p^{m-1}]$, and for $A=v^{m-1}B$ the composite is $p^{m-1}B$ ([canonical maps and (2)][jt46]). So the least positive integer $D$ with $F^{m-1}s=[D]$ is $p^{m-1}$, attained only by $s_m$. This holds for every curve, every good prime and every point, as the 60 cases confirm. The multiplier carries no information about the curve.

**Several primes.** For a finite set $S$ of good primes and levels $m_p$, the least integer is $\mu(\mathbf m)=\prod_{p\in S}p^{m_p-1}$ ([(7)][jt152]). The verifier multiplies out the tensor ring $R_{163}\otimes R_{181}$ for $y^2=x^3+576$ and finds the integers 29,503 and 5,340,043 at levels $(2,2)$ and $(2,3)$. With all $m_p=2$ the least integer is $\prod_{p\in S}p$.

**Is this a reconstruction of the radical?** No. The set $S$ is an input, and the output is the product of its elements. The statement is true and carries no arithmetic. It is non-circular in the logical sense, since nothing is assumed, and it is a re-encoding in the sense that matters: divisibility goes in and divisibility comes out. The internal review words it the same way: the radical "of the **chosen set**", with the selection of the set and a lower bound on its weight still needed (*DEXTER L50* *(private archive)*).

**Where the arithmetic is.** The levels come from the mark test ([(6)][jt128]): the constant jet of $A\in E(\mathbf Z_p)$ reduces into $T_m=\ker\mathcal B$ exactly when $[p+1-a]A\equiv O \bmod p^m$. The operator $\mathcal B$ is the Frobenius polynomial $X^2-aX+p$ applied to the shift. On a constant jet the shift is the identity, so $\mathcal B$ evaluates the polynomial at 1, which is $\#E(\mathbf F_p)$. Hence (6) is the classical depth of $[\#E(\mathbf F_p)]A$ in the formal group. Let $r_p$ be the first rank of $A$ at $p$ and $N_p=\#E(\mathbf F_p)$. For $p\ge5$,

$$\operatorname{depth}_p([N_p]A)=\operatorname{depth}_p([r_p]A)+v_p(N_p/r_p),$$

and the first term is the $p$-adic valuation of the elliptic divisibility sequence of $A$ at its rank of apparition. Dexter's discrepancy $E_n=\sum_{r_p=n}k_p\log p$ is the logarithm of the ratio of the two least integers at levels $m_p=2+k_p$ and $m_p=2$. It is the power excess of the primitive part at rank $n$.

**His own reading agrees.** "This is an exact reformulation of the discrepancy. The second set of levels is selected by the mark, so minimality of either map alone cannot bound that ratio" ([JET-TRANSFER L170][jt170]). The bound $\sum_{r_p=n}k_p\log p=o(n^2)$ is stated as [open][jt149], and the README says the project "makes no claim to have proved abc, Vojta's conjecture or ERH" ([README][dx-readme34]). The sentence that this "recovers the *radical*" ([README L29][dx-readme29]) is the only place where the wording runs ahead of the mathematics.

**Verdict on the radical reconstruction: QUALIFIED.** The algebra is verified. As a mechanism it is a re-encoding of $p$-adic valuation.

### 2.4 Tests on curves

All in [`dexter_mark`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L524-L633) and [`dexter_bad`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L677-L754), in exact arithmetic.

- **37a1 (non-CM, conductor 37), mark $(0,0)$.** At all 106 good primes $5\le p\le600$ the depth law above holds, with the sequence computed by the Somos-4 recursion. Higher contact ($k_p\ge1$) occurs exactly at $p=179$ and $p=593$. Dexter's GP script finds the same two primes among the 9,589 good primes up to $10^5$ ([NON-CM][dx-noncm]).
- **11a1 (non-CM, conductor 11).** Supersingular at 19 and anomalous at 5. On the first ghost pair the least integer is $p^{m-1}$ at ordinary primes and $p^{\lfloor m/2\rfloor}$ at supersingular ones, for $m\le7$, as in his ["Other tests"][jt65]. So the multiplier depends on which pair is normalised.
- **The fixed cubic $y^2=x^3+576$, $P=(-15/4,183/8)$.** $\#E(\mathbf F_{163})=\#E(\mathbf F_{181})=189$. At rank 21 the depth is 1 at 163 and 2 at 181, which is his statement that the mark misses $T_2$ at 163, and lies in $T_2$ but not $T_3$ at 181. The pair is a sample: the primitive part of the rank-21 term has 1,018 digits.
- **The 53-adic family $y^2+y=x^3+Ax$, mark $(0,0)$.** All five coefficients are $\equiv-1 \bmod 53$ with $\#E(\mathbf F_{53})=53$. The depth of $[53]P$ at the mark $P$ is 1, 2, 3, 4, 2 for $A=-1$, 1271, 105204, 7549054, 133294. This matches his [HIGHER-KS table][hks69] and the mark column of the [table in JET-TRANSFER][jt136]. The component-count column of that table was only replayed with his script.
- **Conductor primes and $p<5$.** These are excluded by hypothesis, and the formulas fail there.

| Curve and prime | Reduction | Nonsingular group | What fails |
|---|---|---|---|
| 11a1 at 11 | split node | order 10 | $p+1-a=11$ is not the group order |
| 37a1 at 37 | nonsplit node | order 38 | $p+1-a=39$ is not the group order |
| $y^2=x^3+5$ at 5 (CM) | cusp | order 5 | $p+1-a=6$ |
| 392f1, $y^2=x^3-7x+7$, at 7 (non-CM, type II) | cusp, $a_7=0$ | order 7 | first rank of $(1,1)$ is 7 and $[8]P$ does not reduce to $O$; contact depth 1 at $n=7,14,21,28$ and 2 at $n=49$ |
| 175a1, $y^2=x^3+2160x-54000$, at 5 (non-CM, type III, $c_5=2$) | cusp | order 5 | every odd multiple of $(60,540)$ reduces to the cusp; first rank is $10=c_5\cdot5$, which does not divide 6; the first contact already has depth 2 |

The construction is silent exactly at the primes that carry conductor exponents. For the fixed cubic this excludes only 2 and 3.

### 2.5 Cross-checks against our Wave 20 results

**The carrier classification (B511).** [Our theorem](astra63_w20_audit_w20_big1_turn1_and_frobenius_iff.md#L56-L61) concerns a unital finite flat $\mathbf Z$-algebra with elementwise $p$-power lifts at almost all primes after one localisation. It forces a commutative semisimple part with abelian splitting field. Its [scope line](astra63_w20_audit_w20_big1_turn1_and_frobenius_iff.md#L321) excludes schemes, correspondences and infinite algebras, and Dexter's jets are positive-dimensional group schemes, one prime at a time. So there is no conflict. The classification still says something about his data. For each finite $S$ the ring $\bigotimes_{p\in S}R_p$ is commutative of rank $2^{|S|}$ with multiquadratic splitting field, as B511 requires. For a non-CM curve the fields grow without bound: for $p<200$ the orders $R_p$ of 11a1 span 29 quadratic fields whose discriminant classes have $\mathbf F_2$-rank 23, and those of 37a1 span 31 fields of rank 22 ([`dexter_sol`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L777-L808)). A commutative algebra containing all of them as unital subrings has rank at least $2^{22}$. No finite carrier in the sense of B511 can hold infinitely many $R_p$ of a non-CM curve. For the CM cubic every ordinary $R_p$ lies in $\mathbf Q(\sqrt{-3})$. The step from finite $S$ to all primes is where a global input would have to enter, and (7) is stated for finite $S$ only. See also [B511 in the wiki](../../wiki/pages/10-verified-building-blocks.md#b511-big1-localized-frobenius-carrier-iff-theorem).

**The depth-$n$ wall and S1b.** [Our audit at `0ff3957`, §1.4](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L66-L80) shows that the relative Minkowski absorption at depth $n$ is bounded by $2^{-n-2}D_L+O_n(1)$, so a deeper tower buys nothing that the discriminant does not pay for, and that the S1b family has unbounded poles above unramified primes that no different pays. Dexter's [tower example][ksh70] is the same exchange found independently. For $3+5^3=2^7$ over $\mathbf Q(2^{1/2^n})$ the norms are $64/15$, $32/15$, $16/15$; the saving $n\log2$ is at most the root-discriminant cost $(n+1-2^{-n})\log2$ ([`dexter_ksheight`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L814-L832)). His incidences (6) at $m\ge2$ are unramified higher contacts, the S1b phenomenon. His smooth model detects them without a torsion probe and does not bound them: the component count (4) is maximal at ordinary CM primes even when (6) fails at $m=2$ ([L149][jt149]).

**Toward `OBL-THETA-ABS` or an arithmetic Kodaira–Spencer class?** [`OBL-THETA-ABS`](../coach_reviews/review_01_carbon_20261212.md#L126-L129) asks for a nonzero element of a codifferent-power ideal with a bound on its archimedean norm. Dexter's construction has no metric and no global section; he presents "no archimedean choice" as a feature ([L170][jt170]) and writes that he cannot "derive a global height bound from it" ([L9][jt9]). The internal review reaches the same decision (*DEXTER L207–L212* *(private archive)*). His "higher KS" quantity is the local Serre–Tate depth $d_r$ to which Frobenius lifts at one good prime. That is a legitimate local component. It is not the class of the remark quoted in [our capture of Scholze's MathOverflow answer](carbon_w20_ext_november_unused_ast_scholze_ks_and_ruachtov.md#L129-L130), which concerns a base with differentials across all places. [Our Lane 4 note](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L209-L213) separates a class of a family, a map of cotangents and an arithmetic evaluation, and Dexter makes the same point: derivations of a number field vanish ([KS-HEIGHT][ksh23]). The mechanism is purely local.

### 2.6 Claim table

| ID | Claim | Source | Verdict | Basis |
|---|---|---|---|---|
| D1 | Object, conventions and hypotheses | [WITT-COMPARISON][dx-witt], [L13–L18][jt13] | VERIFIED | Read; standard; consistent across files |
| D2 | Classification (1) of pointed maps $J_1E\to J_mE$ | [L20–L44][jt20] | QUALIFIED | §2.2 |
| D3 | Maps $\mathcal U,\mathcal V$ with $\mathcal U\mathcal V=[p]$; (2); least multiplier $p^{m-1}$ and uniqueness, given (1) | [L46–L58][jt46] | VERIFIED | `dexter_rows` |
| D4 | First-pair minimum $p^{m-1}$ or $p^{\lfloor m/2\rfloor}$; no system compatible under plain truncation | [L65][jt65] | VERIFIED | `dexter_rows`, $m\le7$ |
| D5 | Lean checks the row algebra; finite tests on 87,318 rows | [L67][jt67], [formal README][dx-formal] | VERIFIED | 33 files compiled, kernel constants walked; script replayed; algebra recomputed |
| D6 | Special fibre (3)–(5), count (4), kernel check at 5 | [L91–L126][jt91], [L147][jt147] | QUALIFIED | Proof read, no gap found; replay only (kernel sizes 1, 5, 25; counts 500, 100, 25) |
| D7 | Mark test (6); 163 and 181 at rank 21; numerals 29,503 and 5,340,043 | [L128–L134][jt128], [L170][jt170] | VERIFIED | `dexter_mark`, `dexter_rows`; the identification with $T_m$ inherits D6 |
| D8 | Table at 53: component count and mark | [L136–L144][jt136] | QUALIFIED | Mark column recomputed; count column replay only |
| D9 | Several primes: $\mu(\mathbf m)=\prod p^{m_p-1}$, given (1) | [L152–L171][jt152] | VERIFIED | Tensor ring multiplied out |
| D10 | This "recovers the radical" | [README L29][dx-readme29] | QUALIFIED | §2.3: re-encoding |
| D11 | Scope: no global height bound, bound open, no claim on abc, Vojta or ERH | [L9][jt9], [L149][jt149], [README][dx-readme34] | VERIFIED | Confirmed by §2.3 and §2.5 |
| D12 | 37a1 orbit: higher contact only at 179 and 593 | [NON-CM][dx-noncm] | VERIFIED | Independent to 600; his script to $10^5$ |
| D13 | Pointed sections of ordinary jets fail over $\mathbf Q$ and over number fields for non-CM curves | [JET-RIGIDITY][dx-rig], [L3][jt3] | UNVERIFIED | Read only |
| D14 | KS-HEIGHT: least norm $64/15$; tower norms; the saving is paid in the discriminant | [L31][ksh31], [L70–L85][ksh70] | VERIFIED | `dexter_ksheight` |
| D15 | HIGHER-KS table at 53 | [L69–L82][hks69] | VERIFIED | Depths recomputed exactly |

## 3. Target 2: Brox

### 3.1 The delta since `a8adec0`, and what was audited

The delta on `main` is [one documentation commit][bx-cmp]. `BOTTLENECKS.md` is a register of ten open problems, and `INDEPENDENT_RESEARCH.md` invites one researcher to attempt all of them from the snapshot `a8adec0` ([mandate][bx-ir]). No proof file changed. The register links four specialist replies on other branches and labels them "reported advances, not independently certified by this register" ([L135–L142][bn-new]).

BN-07 rests on the H line, the arithmetic Hodge extension, whose files AHE3 to AHE33 are on the H branch. I audited the register's statements, the Milestone 2 reduction in depth, and from the H line at `fe71dd9` the items that decide what Milestone 2 means: AHE3, AHE5, AHE14, AHE15, AHE21, AHE30 and AHE31. From the C line I checked AP192. The rest of the H line was read in part and is listed as unverified (X16).

### 3.2 The arithmetic Hodge extension and its size

For a semistable $E/\mathbf Q$ of squarefree conductor $N$, let $w$ be the class of the Néron differential and $v$ the second generator of the integral Weierstrass lattice in de Rham cohomology. In the Hodge decomposition $v=\alpha w-(\pi/A)\bar w$, where $A$ is the covolume of the Néron period lattice. Brox's lattice is $U=\mathbf ZNw+\mathbf Z(v+rw)$, where $r \bmod N$ is fixed by the nodes: $r\equiv-x_p \bmod p$ for the node $(x_p,y_p)$ at each $p\mid N$. Its size is ([AHE1–2][ahe1])

$$e^{s(U)}=\frac A\pi\min_{m\equiv r\,(N)}\lvert\alpha+m\rvert,\qquad \alpha=-\frac{b_2}{12}-\frac{\pi^2}{3\Omega_1^2}E_2^\ast(\tau),\qquad h_F=-\tfrac12\log A .$$

Since $\alpha$ is real, put $d_E=\operatorname{dist}((\alpha+r)/N,\mathbf Z)\in[0,\tfrac12]$, as in [our Wave 18 audit](../wave-18/astra_w18_josebrox_a8adec0_audit.md#L150). Then

$$s(U)=\log N+\log d_E-2h_F-\log\pi .\tag{3.1}$$

**Checked here**, [`brox_size`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L926-L1006). An independent route (inversion of $j$ on the real locus, Lambert series for $E_2,E_4,E_6$, nodes by exhaustive search) gives $s(U)$ inside both certified intervals: $[1.090264801924,\,1.090264801925]$ for 11a1 with $r=6$, and $[2.434888265457,\,2.434888265458]$ for 37a1 with $r=32$; the nearest coefficient is $m=-5$ in both. Identity (3.1) holds to 30 digits. Three planted errors per curve leave the interval: $r=+x_p$, $E_2$ in place of $E_2^\ast$, and a doubled period.

**The near-CM family** ([AHE3][ahe3]). Brox takes $E_n:y^2+y=x^3-nx$ with $3\nmid n$, a semistable family that contains 37a1. He shows $A_n\asymp n^{-1/2}$ and $\alpha_n=O(1/n)$. For the lattice $L$ that ignores the conductor this gives $s(L)\le-6h_F+O(1)$, so no bound with $\delta<6$ holds for $L$. For $U$ the node congruences change the answer. No admissible $m$ is zero, so $\lvert\alpha_n\rvert<\tfrac12$ gives $s(U)\ge-2h_F-\log2\pi$ on the tail. When $4n-3$ is prime every admissible $m$ has $2m+1\equiv0 \bmod 4n-3$, so $\lvert m\rvert\ge2n-2$ and $e^{s(U)}\ge c\sqrt n$.

Checked in `brox_size` at 110 digits for $n$ up to $10^5$: $n\,\alpha_n\to0.10165$, $\sqrt n\,A_n\to6.87519$ and $s(L)+6h_F\to-7.2868$. For $n=2,4,5,8,10,11$ the nearest admissible coefficient is $m=212,\,890,\,-1794,\,3581,\,-7197,\,37740$, and $e^{s(U)}$ runs from 330 to 24,903. **VERIFIED.** So the conductor lattice is essential: the bound of Milestone 2 is false for $L$ and open for $U$.

### 3.3 The reduction from Milestone 2

**Statement** ([BN-07][bn07]). If $s(U_E)\ge-\delta h_F(E)-C$ with $\delta<2$ on a family, then $(2-\delta)h_F(E)\le\log N_E+O(1)$.

**Proof and constant.** By (3.1) the hypothesis is equivalent to

$$(2-\delta)h_F+\log\frac1{d_E}\le\log N-\log\pi+C .\tag{3.2}$$

Since $d_E\le\tfrac12$, this gives $(2-\delta)h_F\le\log N-\log2\pi+C$. The $O(1)$ is $C-\log2\pi$. Bad primes enter through $N$ and through $r$; the archimedean place enters through $A$ and $E_2^\ast(\tau)$. Nothing else is used.

**Is it circular?** No. The implication assumes nothing about conductors or heights. Brox adds the right warning himself: "Do not prove the lower size bound by first using the desired conductor-height inequality", and notes that a lower bound on the normalised distance alone is not enough "since s(U) includes log N-2 h_F" ([AHE0][ahe0]).

**On the Frey locus this is AHE5** ([AHE5][ahe5]). For a primitive triple with $16\mid abc$ Brox gives the minimal model $Y^2+XY=X^3+\frac{b-a-1}4X^2-\frac{ab}{16}X$, with $\Delta_{\min}=(abc)^2/2^8$ and conductor $\operatorname{rad}(abc)$, or $\operatorname{rad}(abc)/2$ when $16\,\Vert\,abc$. He proves $h_F\ge\tfrac12\log H-O(\log(2+\log H))$ for $H=\max(a,b,c)$ and concludes that $s(U)\ge-\delta h_F-C$ on the family implies $(1-\delta/2)\log H\le\log\operatorname{rad}(abc)+O(\log(2+\log H))$. When the even term has 2-adic valuation at most 3 he passes to a fixed number field. I re-derived the case over $\mathbf Q$: the model, discriminant and conductor on the twelve curves of §3.5; the upper bound from (3.1); and the height from the area formula $A=16K(t)K(1-t)/H$ of §3.5, which the grid stages confirm against Weierstrass periods. The fixed-field case was read only, so X12 is **QUALIFIED**. Our Lane 3 audit uses the same minimal model ([L165](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L165)), and the internal review records the same consequence (*BROX L150* *(private archive)*).

**How strong is the hypothesis?** By (3.2) it is the conclusion with the extra nonnegative term $\log(1/d_E)$ on the small side. So it is strictly stronger than what it is meant to prove.

1. For any $\delta<2$ it gives $\log\lvert\Delta_{\min}\rvert\le\frac{12}{2-\delta}\log N+O(1)$, a polynomial Szpiro bound on the family, because $h_F\ge\frac1{12}\log\lvert\Delta_{\min}\rvert-O(1)$. No polynomial bound is known.
2. On semistable Frey curves it gives $c\ll_\epsilon\operatorname{rad}(abc)^{2/(2-\delta)+\epsilon}$, by AHE5. Polynomial abc is open.
3. As $\delta\to0$ it approaches Szpiro's conjecture with exponent 6 and, on the Frey locus, abc with exponent $1+\epsilon$. At $\delta=0$ with a constant it would give $c\ll\operatorname{rad}(abc)\log c$ on that locus, which is expected to fail (Stewart–Tijdeman; cited from memory, and I did not check that their triples meet the Frey congruences).
4. Beyond the conductor–height inequality it asserts $d_E\ge c\,e^{(2-\delta)h_F}/N$. On curves near the extremal line $2h_F\approx\log N$ this is $d_E\gg N^{-\delta/2}$. On the Frey locus it is an inhomogeneous approximation statement for the transcendental function $f$ of §3.5 at rational points. Brox states that no irrationality measure of that kind is asserted ([AHE14, last paragraph][ahe14m]).

**Qualitative finiteness.** Even $s(U_E)>-\infty$, which is $d_E\ne0$, is not proved for every semistable $E/\mathbf Q$. Brox says so twice: the zero-distance case "is s=-infinity, not a removable exception" ([AHE0][ahe0]), and "No proof of qualitative nonvanishing for all non-CM curves is claimed" ([AHE3][ahe3]). His census certifies $d_E\ne0$ on every Frey triple of height at most $2^{20}$. For a non-CM curve $\alpha_E$ is a non-constant rational function of the periods and quasi-periods, so $d_E\ne0$ would follow from Grothendieck's period conjecture. I know of no unconditional proof and did not search the literature.

**Verdict.** The implication is VERIFIED (X3). As a route it is QUALIFIED (X4): valid and non-circular, with a hypothesis harder than its target and no proof method on offer. The register itself calls Milestone 2 "highest and open".

### 3.4 A dictionary to our objects

**The Petersson side.** On the $\Gamma_0(N)$-optimal curve the Manin constant is 1 in the semistable case. The corrected metric statement of our Lane 3 audit reads $2m_f\operatorname{area}(\Lambda_E)=8\pi^2\lVert f\rVert^2$, so the primal minimum that `OBL-PET-REP` bounds from below is $\delta_f=\lVert f\rVert^2/m_f=A/4\pi^2$ ([corrected statement](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L161-L163)). The earlier dual-lattice form of that minimum is refuted and is not used here ([active erratum](ACTIVE_ERRATA.md#L7)). With (3.1),

$$e^{s(U_E)}=4\pi N\,d_E\,\delta_f=\frac{L_f}{2\pi^2}\cdot\frac{N^2d_E}{m_f},\tag{3.3}$$

where $L_f=L(1,\operatorname{Sym}^2f)$ in unitary normalisation. The second equality is [the identity of our Wave 18 audit](../wave-18/astra_w18_josebrox_a8adec0_audit.md#L150). The first is one line from (3.1) and the corrected statement. A later third-family audit verified the corrected statement ([row T2-C07](carbon_w20_crossfamily_audit_716421e_a515b6f_af0a62b_62b18b3.md#L77)). Neither internal identity was re-audited here.

- Milestone 2 at $\delta$ gives $\delta_f\ge c'N^{-2/(2-\delta)}$, the first clause of [`OBL-PET-REP`](../coach_reviews/review_01_carbon_20261212.md#L129) at $\epsilon=\delta/(2-\delta)$. Milestone 2 for every $\delta>0$ gives that clause for every $\epsilon>0$.
- Our Lane 3 audit shows that this clause for all $\epsilon$ on the signed Frey locus is equivalent to rational abc, and it stresses that this is not a proof of repulsion ([L167](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L167)). AHE5 reaches abc from Milestone 2 by the same height asymptotic. The two programmes meet at one statement.
- The converse fails: a lower bound for $\delta_f$ says nothing about $d_E$. So BN-07 is the first clause of `OBL-PET-REP` plus a separation statement for $d_E$.
- In terms of the modular degree, Milestone 2 reads $m_f\le(L_f/2\pi^2)N^2d_E\,e^{\delta h_F+C}$: the degree bound $m_f\ll N^{2+\epsilon}$ with the extra factor $d_E$.
- (3.3) is stated for the optimal curve. A Frey curve is isogenous to the optimal curve of its class with area ratio between $1/5040$ and $5040$, and the ratio is 2, 2 and 4 in three computed cases ([L165](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L165), [table](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L171-L175)). The size itself is not known to be an isogeny invariant. On Frey models (3.3) therefore holds up to that bounded factor, with $d_E$ of the Frey model.

**The Eisenstein number.** With $G_2^\ast(\Lambda)=\lim_{s\to0^+}\sum_{\omega\ne0}\omega^{-2}\lvert\omega\rvert^{-2s}$, one has $G_2^\ast(\Lambda_E)=(\pi^2/3\Omega_1^2)E_2^\ast(\tau)$, so

$$\alpha_E=-\frac{b_2}{12}-G_2^\ast(\Lambda_E).\tag{3.4}$$

The harmonic lift is the differential of the lattice-invariant function $\zeta(z)-G_2^\ast z-(\pi/A)\bar z$, the completed Weierstrass zeta function behind the Weierstrass mock modular form (Alfes–Griffin–Ono–Rolen; cited from memory). So $d_E$ measures how far the weight-two Eisenstein number of the Néron lattice is from the residue class $-r-b_2/12$ modulo $N$.

**CM controls**, in `brox_size`. For ten CM models over $\mathbf Q$ ($j=-3375$, $-32768$, $8000$, $-884736$, $-12288000$, $54000$, two with $j=0$, two with $j=1728$) the number $\alpha$ is a rational integer to 30 digits: $0,1,-1,2,2,1,0,0,0,0$. The CM action splits the Hodge filtration over the CM field, and $\alpha$ is real. For 11a1 and 37a1, $\alpha=-0.04791358\ldots$ and $0.11321933\ldots$ are not within $10^{-7}$ of any rational of denominator at most 300. So the lower bound cannot be soft: it must use non-CM arithmetic, and it is the semistable domain that excludes the degenerate case. Brox treats integral CM splittings in AHE3 and AHE32, which were read only.

**A sweep**, [`brox_sweep`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1450-L1507). Over the 569 optimal semistable curves of conductor at most 600, $d_E\le\tfrac12$ always. The smallest value is $d_E=5.0\times10^{-4}$ at 357a1, which is $N^{-1.293}$, and 54 curves have $d_E<N^{-1/2}$. The minimum of $Nd_E$ is 0.1785, against 0.1638 for uniformly distributed classes. The ratio $A\,m_f/N$ stays in $[0.089,\,0.801]$. On this sample I see no repulsion of $d_E$ from zero.

### 3.5 Frey curves: the certified census, replicated and extended, and a stress test beyond it

**The exact grid** ([AHE14][ahe14]). Take a primitive triple $L+R=H$ of gaps between the sorted roots of the Frey cubic, with the even gap divisible by 16. Put $t=L/H$, $K=K(t)$, $K'=K(1-t)$, $g=1-E(t)/K(t)$, $w_0=\pi/(4KK')$ and $f=g+w_0$. For a gap $n$ let $d_n=\operatorname{rad}(n)$ if $n$ is odd, and $4\operatorname{rad}_{\rm odd}(n)$ or $8\operatorname{rad}_{\rm odd}(n)$ if $n$ is the even gap with $v_2(n)=4$ or $v_2(n)>4$. Put $D=H/d_H$. Brox's formula is

$$e^{s(U)}=\frac{4KK'}\pi\,\min_{j}\,\Bigl\lvert f(t)-\frac jD\Bigr\rvert ,\qquad d_L\mid j,\quad d_R\mid D-j .\tag{14.1}$$

In the notation of §3.2, $A=16KK'/H$ and $N\,d_E=\tfrac H4\min_j\lvert f(t)-j/D\rvert$.

**Exterior exclusion** ([AHE14][ahe14x]). Legendre's relation gives $E(1-t)/K'-g=2w_0$, and $0<g$, $E(1-t)/K'<1$. Hence $f>w_0$ and $1-f>w_0$. A lift with $j\le0$ has norm at least $(4KK'/\pi)f>1$, and one with $j\ge D$ has norm at least $(4KK'/\pi)(1-f)>1$. So $s(U)<0$ needs an admissible $j$ strictly inside $(0,D)$, and then $D\ge d_L+d_R$. This turns the question "is $s(U)<0$?" into an integer enumeration followed by a few evaluations. I re-derived the two lines above; they are his.

**Replication.** Two independent routes, both written for this audit.

- Exhaustive, [`brox_grid`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1291-L1399): every eligible triple is evaluated by the AGM with node residues from the Chinese remainder theorem. On all 319,076 triples with $H\le4096$ the residue class lies on Brox's progression ($u=-4m-e_3$, $d_Hd_L\mid u$, $d_Hd_R\mid H-u$, $d_Ld_Rd_H=4N$). Exactly eight sizes are negative, at his [certified values][ahe15] to $10^{-9}$. A second run to $H\le2^{15}$ evaluates 20,403,334 triples and finds 32 negative sizes, none at a triple without an interior lift.
- Sparse, [`brox_shadow`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1402-L1447) with [`shadow_scan`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1199-L1282): eligible triples are counted by totients; candidates with $D\ge d_L+d_R$ are enumerated from lists sorted by $d$; interior lifts are evaluated by the AGM. This is the method of [AHE21][ahe21], implemented from its description. It reproduces every number he states, and it agrees with the exhaustive route on the set of negative sizes up to $2^{15}$.

| Height bound | Eligible triples | $D\ge d_L+d_R$ | Interior triples | Interior lifts | $s(U)<0$ | Minimum of $s(U)$ | Stated by Brox |
|---|---:|---:|---:|---:|---:|---|---|
| $2^{12}$ | 319,076 | 159 | 22 | 24 | 8 | $-5.0366$ at $(1,512,513)$ | all six ([AHE15][ahe15]) |
| $2^{15}$ | 20,403,334 | 1,479 | 105 | 122 | 32 | the same | not stated |
| $2^{20}$ | 20,888,283,851 | 55,902 | 891 | 1,186 | 267 | $-7.2686$ at $(80000,453871,533871)$ | all six ([AHE21][ahe21]) |
| $2^{22}$ | 334,211,933,881 | 231,613 | 1,814 | 2,442 | 562 | the same | beyond his range |
| $2^{24}$ | 5,347,384,910,856 | 1,091,362 | 3,600 | 4,972 | 1,112 | the same | beyond his range |

His two further printed values are reproduced as well: the shadow coordinate $3800/13689$ of the minimum, and the size in $[0.057133080611,\,0.057133080612]$ with coordinate $7581/65536$ at $(1701,1046875,1048576)$ ([pole control][ahe21p]). My evaluations are in double precision. On every range the least interior norm closest to 1 is at distance at least $1.1\times10^{-3}$ in log scale, far above rounding. His are interval-certified. The counts are exact integers in both. X13, X14 and X15 are **VERIFIED**.

**Two sources of negative size.** By (3.1), $s(U)=u_E+\log(2d_E)$ with the trivial upper bound $u_E=\log N-2h_F-\log2\pi$.

- *Resonance.* $u_E>0$ and $d_E$ small: an interior shadow fraction $j/D$ happens to lie close to $f(t)$. This is the case for all 8 negative sizes up to $2^{12}$, for 240 of the 267 up to $2^{20}$ and for 971 of the 1,112 up to $2^{24}$. At the two record triples $d_E=8.1\times10^{-4}$ and $1.4\times10^{-4}$, with $u_E=1.39$ and $0.91$. The least $d_E$ among the negative sizes is $4.0\times10^{-5}$.
- *Quality.* $u_E<0$: the radical is small against the height. This is the abc regime, and the certified range holds few such triples.

**A stress test in the quality regime.** For twelve coprime triples $a+b=c$ with $16\mid abc$, seven of them beyond height $2^{20}$, the stage [`brox_frey`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1075-L1162) builds the minimal semistable Frey model, checks $\Delta_{\min}=(abc)^2/2^8$ and multiplicative reduction at every bad prime, finds the node residues in three ways, and evaluates $s(U)$ at 60 digits by Weierstrass periods and $E_2^\ast$. The same route reproduces ten of Brox's certified intervals.

| Triple | Quality | $N$ | Szpiro ratio | $h_F$ | $d_E$ | $s(U)$ |
|---|---:|---:|---:|---:|---:|---:|
| $1+3^2\cdot7=2^6$ | 1.1127 | 42 | 2.959 | $-0.157$ | 0.32338 | 1.779 |
| $1+2^4\cdot5=3^4$ | 1.2920 | 15 | 4.434 | $-0.056$ | 0.15429 | $-0.194$ |
| $3+5^3=2^7$ | 1.4266 | 30 | 4.708 | 0.218 | 0.22564 | 0.332 |
| $1+2^5\cdot3\cdot5^2=7^4$ | 1.4557 | 210 | 4.785 | 1.448 | 0.41298 | 0.422 |
| $7^3+3^{10}=2^{11}\cdot29$ | 1.5471 | 1218 | 7.049 | 3.194 | 0.23589 | $-1.872$ |
| $239+5^8\cdot17^3=2^{10}\cdot37^4$ | 1.5028 | 1503310 | 6.392 | 7.959 | 0.43444 | $-3.672$ |
| $283+5^{11}\cdot13^2=2^8\cdot3^8\cdot17^3$ | 1.5808 | 1876290 | 6.721 | 8.654 | 0.35994 | $-5.031$ |
| $11^2+3^2\cdot5^6\cdot7^3=2^{21}\cdot23$ | 1.6260 | 53130 | 6.876 | 6.204 | 0.06673 | $-5.380$ |
| $5^3+2^9\cdot3^{17}\cdot13^2=11^5\cdot17\cdot31^3\cdot137$ | 1.5367 | 309733710 | 6.357 | 12.091 | 0.38834 | $-6.721$ |
| $13\cdot19^6+2^{30}\cdot5=3^{13}\cdot11^2\cdot31$ | 1.5270 | 2526810 | 8.462 | 9.159 | 0.48341 | $-5.447$ |
| $19\cdot1307+7\cdot29^2\cdot31^8=2^8\cdot3^{22}\cdot5^4$ | 1.6235 | 4688222070 | 7.154 | 15.130 | 0.33159 | $-10.241$ |
| $3^{18}\cdot23\cdot2269+17^3\cdot29\cdot31^8=2^{10}\cdot5^2\cdot7^{15}$ | 1.5222 | 167490523410 | 8.245 | 17.184 | 0.38224 | $-10.630$ |

Quality is $\log c/\log\operatorname{rad}(abc)$ and the Szpiro ratio is $\log\Delta_{\min}/\log N$. For $16\,\Vert\,abc$ the curve has good reduction at 2, so $N=\operatorname{rad}(abc)/2$. The triple with $N=53130$ is also in the table of our Lane 3 audit.

**What the data say.**

- Beyond $2^{20}$ the size is negative on all seven curves, down to $-10.63$, and $-s(U)/h_F$ lies in $[0.46,\,0.87]$. Here $d_E\ge0.067$, so the size follows the quality: $s\approx-2(1-1/q)\,h_F$ for quality $q$.
- The least admissible constant in $s\ge-\delta h_F-C$ over every triple up to $2^{24}$ is $C(0)\ge7.27$, $C(\tfrac12)\ge5.01$, $C(1)\ge4.28$, $C(2)\ge3.53$. The first two are forced by $(80000,453871,533871)$, the others by $(1,512,513)$. Both are resonances at ordinary quality (1.12 and 1.32). The stress list raises $C(0)$ to 10.63 and does not raise $C(\delta)$ for $\delta\ge\tfrac12$.
- The record size did not move between $2^{20}$ and $2^{24}$, a range with 256 times as many triples.
- $A\,c/(1+\log(c^2/ab))$ stays in $[13.39,\,19.56]$ across the stress list. This is the height asymptotic used in §3.3.
- These are finite data. They refute nothing, because $C$ is free. They show which term Milestone 2 must control: in the certified range it is the distance $d_E$, which the conductor–height inequality does not see.

### 3.6 Comparison with our obligations

**`OBL-THETA-ABS`.** [The obligation](../coach_reviews/review_01_carbon_20261212.md#L126-L129) asks for the existence of a small nonzero vector in a codifferent-power ideal. A lower bound for $s(U)$ asserts that a rank-two lattice has no short lift of its quotient generator. The polarity is opposite, and neither statement implies the other. The common feature is the missing step: an archimedean estimate coupled to all finite places with no slack. Brox's BN-01 and BN-02 name that same gap.

**`OBL-PET-REP`.** By (3.3) the size is the primal Petersson minimum times $4\pi Nd_E$. Milestone 2 implies the first clause of the obligation and is implied by it only together with a lower bound for $d_E$. The covering clause has no analogue: [our audit](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L84-L99) refuted a covering bound by exhibiting $\mu(L_{37})=52/51>1$, whereas the quotient of $U$ has rank one, so $d_E\le\tfrac12$ and the upper bound $2h_F+s(U)\le\log N-\log2\pi$ is automatic. The difficulty is at the other end, separation from zero.

**B01, all-cusps divisibility.** [B01](astra63_w20_audit_w20_big4_turn1_and_b01_divisibility.md#L52-L74) proves $m_f\mid q$ for integral row operators. It is an integrality statement inside the holomorphic line $F^1$, and it pins $\delta_f$ to the covolume. The size $s(U)$ uses the whole of $H^1_{\rm dR}$: the position of the second generator against the Hodge splitting. B01 gives no information on $d_E$.

**H06 and S1b.** AHE31 (§3.8) shows the size dropping under a base change whose root discriminant grows. This is the exchange of [our S1b test](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L80) and of Dexter's tower: the saving moves into the discriminant.

**`OBL-BOOKER-LAGUERRE`.** No overlap. BN-10 is the general positivity gap for ERH and Artin, and the register says that Diophantine degree inequalities do not imply it. Nothing in the repository concerns the cusp-Laguerre matrix or the benchmark at 41959.

### 3.7 The ten bottlenecks

All ten are open by the register's own account. None moves `K_exact`, `K_qual` or an obligation.

| Entry | Problem, in the register's terms | Nearest item on our frontier | New and sound here? |
|---|---|---|---|
| [BN-01][bn01] | Independent conductor-sensitive lower degree estimate (arithmetic positivity) | The missing absolute norm bound of `OBL-THETA-ABS`; `ANCHOR-ABC` | No. Problem statement only |
| [BN-02][bn02] | A Weil-type arithmetic base with differentials and an arithmetic Kodaira–Spencer class | The remark quoted in §2.5; our Lane 4 separation | No. Problem statement only |
| [BN-03][bn03] | Higher supported additive-period comparison at the weight-four $p=5$ calibration | None; internal calibration | AP192 (C39) is sound: §3.8 |
| [BN-04][bn04] | Integral secondary operation with simultaneous cup coherence | None | Not checked (E27) |
| [BN-05][bn05] | Exact marked scalar on the Legendre fibre at $96/215$ | None; one finite 2-adic target | Not checked (A45) |
| [BN-06][bn06] | Joint incidence of contact depth and cyclotomic order, with logarithmic weights | Dexter's open bound $\sum k_p\log p=o(n^2)$; our S1b contacts | No. The same wall in three programmes |
| [BN-07][bn07] | Lower size of the arithmetic Hodge extension; Milestone 2 | `OBL-PET-REP` through (3.3) | The reduction and the Frey census are verified. The exact grid of AHE14 is new and sound. The route is qualified: §3.3 to §3.5 |
| [BN-08][bn08] | Capacitary formal leaves | None | No; stalled by its own account |
| [BN-09][bn09] | Unified logarithmic shtukas | None | No; inactive. The register's label "Carbon" for this line is unrelated to our reviewer of that name |
| [BN-10][bn10] | Geometric trace and signed positivity for GRH and Artin | `ANCHOR-ERH`, `ANCHOR-ARTIN`, `ANCHOR-DED` | No. Problem statement only |

The [dependency map][bn-map] is consistent with this reading: BN-07 is "a genuinely independent route to conductor-height bounds", and none of BN-03, BN-04 and BN-05 alone implies BN-01. The exceptional-grid counting of CP-082 predates the delta. The register rightly says that such moments "are not uniform separation".

### 3.8 The specialist reports

- **C39, AP192** ([statement][ap192], [reply][c39]). For every odd prime $p$, $M=p^n$ and contact depth $v\ge1$, the exceptional Kummer class has order $p^e$ with $e=\max(0,\,n-\max(0,\lfloor v/M-1/(p-1)\rfloor))$. **VERIFIED** by an independent depth calculus with explicit roots for $p\in\{3,5,7\}$ and $n\le3$ ([`brox_ap192`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1520-L1610)). It agrees with both ends of [our Wave 18 statement](../wave-18/astra_w18_josebrox_a8adec0_audit.md#L112) (full order for $v\le p$, trivial class for $v>Mn+M/(p-1)$) and gives the exact order in between. It is local and moves no obligation. The internal review adds a dyadic extension (*BROX L162–L174* *(private archive)*), which was not audited here.
- **H06, AHE30 and AHE31** ([AHE30][ahe30], [AHE31][ahe31], [reply][h06]). AHE31: for 11a1 over $K=\mathbf Q(6^{1/11})$ the root of $X^{11}-6$ is an admissible coefficient, since $X^{11}-6\equiv(X-6)^{11} \bmod 11$. Its lift has norm below 0.722, while the rational minimum is above 2.97. **VERIFIED** numerically. AHE30, the base-change bound $S_{\mathbf Q}/\operatorname{rd}(K)^2\le S_K$: only its consistency with that example was checked, with $\operatorname{rd}(K)=11\cdot6^{10/11}$; the proof was read and not re-derived. **QUALIFIED.** AHE32 and AHE33 were read only.
- **A45** ([reply][a45]) and **E27** ([reply][e27]): narrow 2-adic and weighted-cup calibrations inside BN-05 and BN-04. Read; not replayed. **UNVERIFIED.** Neither bears on an obligation.

### 3.9 Claim table

| ID | Claim | Source | Verdict | Basis |
|---|---|---|---|---|
| X1 | The delta is one documentation commit from the snapshot `a8adec0` | [compare][bx-cmp], [mandate][bx-ir] | VERIFIED | Diff of the two trees |
| X2 | Size formula, residue rule, upper bound $2h_F+s\le\log N-\log2\pi$, two certified examples | [AHE1–2][ahe1] | VERIFIED | `brox_size`: 12 digits, six mutations |
| X3 | Milestone 2 implies $(2-\delta)h_F\le\log N+O(1)$ | [BN-07][bn07] | VERIFIED | §3.3, constant $C-\log2\pi$ |
| X4 | Milestone 2 as a non-circular route to conductor–height | [BN-07][bn07], [AHE0][ahe0] | QUALIFIED | §3.3 to §3.5 |
| X5 | Status statements of BN-01 to BN-10; newer reports "not independently certified" | [register][bn01], [L135–L142][bn-new] | VERIFIED | Accurate and consistent; nothing is claimed closed |
| X6 | AHE30, base-change estimate | [AHE30][ahe30] | QUALIFIED | Consistency with AHE31 only |
| X7 | AHE31, varying-field counterexample at 11a1 | [AHE31][ahe31] | VERIFIED | `brox_size` |
| X8 | AP192, exceptional Kummer order for all odd primes | [AP192][ap192] | VERIFIED | `brox_ap192` |
| X9 | A45: A243–A245 | [reply][a45] | UNVERIFIED | Read only |
| X10 | E27: RA198–RA200 | [reply][e27] | UNVERIFIED | Read only |
| X11 | AHE3: $s(L)\le-6h_F+O(1)$ on $E_n$; $e^{s(U)}\ge c\sqrt n$ when $4n-3$ is prime | [AHE3][ahe3] | VERIFIED | `brox_size`, $n\le10^5$ and six exact cases |
| X12 | AHE5: Frey bridge from Milestone 2 to $(1-\delta/2)\log H\le\log\operatorname{rad}(abc)+O(\log\log H)$ | [AHE5][ahe5] | QUALIFIED | Case over $\mathbf Q$ re-derived and checked; fixed-field case read only |
| X13 | AHE14: exact grid formula (14.1) and exterior exclusion | [AHE14][ahe14], [exclusion][ahe14x] | VERIFIED | Progression checked on 319,076 triples; exclusion re-derived and confirmed to $2^{15}$ |
| X14 | AHE15: complete decision for $H\le4096$, eight negative sizes | [AHE15][ahe15] | VERIFIED | Both routes; all counts, values and shadow coordinates |
| X15 | AHE21: complete decision for $H\le2^{20}$, 267 negative sizes, unique minimum | [AHE21][ahe21] | VERIFIED | Sparse route; all counts; double precision with margin $1.8\times10^{-3}$ |
| X16 | Rest of the H line: AHE4, AHE6 to AHE13, the estimates and density theorem of AHE14, AHE16 to AHE20, AHE22 to AHE29, AHE32, AHE33 | [density theorem][ahe14d], [reply][h06] | UNVERIFIED | Read in part |

## 4. Target 3a: Lui

### 4.1 Formal status

The repository has nine files. `QSandbox/QInteger.lean` (368 lines) and `QSandbox/NoGo.lean` (61 lines) hold the mathematics. They compile on the stated toolchain ([README L3][lu-r3]), and the kernel walk finds no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. I read the two main statements against the prose.

- [`qabc_conditional`][lu-qabc]: for a map $D:\mathbf Z[q]\to\mathbf Z[q]$ that is only additive, positive coprime $a+b=c$, the three truncation hypotheses, $W(1)\ne0$ and $\lvert W(1)\rvert\le K\,a\,b\,c^{\varepsilon}$, it concludes $c^{1-\varepsilon}\le K\operatorname{rad}(a)\operatorname{rad}(b)\operatorname{rad}(c)$. Here $W=[a]\,D(q^a[b])-q^a[b]\,D([a])$. There is no hidden hypothesis.
- [`no_frobenius_killing_derivation`][lu-nogo]: a $\mathbf Q$-derivation $D$ of $\mathbf Q[q]$ with $\Phi_{p^2}\mid D(\Phi_{p^2})$ for every prime $p$ is zero.

Notation: $[n]=\prod_{d\mid n,\,d>1}\Phi_d$, $\operatorname{qrad}(n)=\prod_{p\mid n}\Phi_p$ and $\operatorname{qcof}(n)=[n]/\operatorname{qrad}(n)$, with values $n$, $\operatorname{rad}n$ and $n/\operatorname{rad}n$ at $q=1$ ([`qint`][lu-qint], [`qrad`][lu-qrad], [`qcof`][lu-qcof]).

### 4.2 What the conditional theorem contains

**For derivations it is vacuous.** Let $D=g\cdot d/dq$ with $g\in\mathbf Z[q]$. Since $[n]$ is squarefree, the truncation hypothesis $[a]\mid\operatorname{qrad}(a)\,D[a]$ is equivalent to $\operatorname{qcof}(a)\mid g$, and likewise for the other two terms. The three cofactors are pairwise coprime, so (Trunc) holds exactly when $\operatorname{qcof}(a)\operatorname{qcof}(b)\operatorname{qcof}(c)\mid g$. Lui's own identity $2W_{d/dq}(1)=abc$ ([`two_mul_wr_derivative_eval_one`][lu-two]) then gives, when $W(1)\ne0$,

$$\lvert W(1)\rvert\ \ge\ \frac{abc}{\operatorname{rad}(abc)}\cdot\frac{abc}2 .$$

With (Ar) this forces $ab\,c^{2-\varepsilon}\le2K\operatorname{rad}(abc)\le2K\,abc$, so $c^{1-\varepsilon}\le2K$. For a derivation, even one chosen for the triple, the three hypotheses hold together only for bounded $c$.

**For additive maps it restates its conclusion.** $\mathbf Z[q]$ is free, so additive maps are arbitrary on a basis. The set $\{[a],\,q^a[b]\}\cup\{q^i:i\ne0,a\}$ is a basis. Define $D([a])=[a]\operatorname{qcof}(c)$ and $D=0$ on the rest. Then (Trunc) holds for every coprime triple, $W(1)=-ab\,c/\operatorname{rad}(c)\ne0$, and (Ar) reads $c^{1-\varepsilon}\le K\operatorname{rad}(c)$. The theorem then concludes the weaker $c^{1-\varepsilon}\le K\operatorname{rad}(a)\operatorname{rad}(b)\operatorname{rad}(c)$.

**The internal review goes further on the additive side.** It derives the exact set of values of $W(1)$ over additive maps that satisfy the truncation hypotheses, and an "unrestricted equivalence" between the per-triple existential condition and the target inequality (*CONSTRUCTIONS L34–L54* *(private archive)*, *L70* *(private archive)*). That derivation was not audited here. The witness above is consistent with it: its $W(1)$ is a multiple of $abc/\operatorname{rad}(abc)$.

**Checked** in [`chris_qint`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1719-L1801) on all coprime triples with $c\le40$: the equivalence for (Trunc), with every single cyclotomic factor shown necessary; $2\lvert W(1)\rvert=(abc)^2/\operatorname{rad}(abc)$ for the minimal $g$; with $K=1$ and $\varepsilon=\tfrac12$ the hypotheses are jointly satisfiable only for $c\le4$; and the additive witness.

**Verdict.** The theorem is formally valid. All of its content is the size hypothesis (Ar), which is the missing archimedean estimate. Lui says this in softer words: "D may depend on the triple. If it does, the hypotheses are close to restating abc" ([README][lu-r34]). **QUALIFIED.**

### 4.3 The no-go, its sharpness and the Habiro question

Lui's theorem needs the hypothesis at every prime. It is sharp: $D=\Phi_4\Phi_9\cdot d/dq$ satisfies $\Phi_{p^2}\mid D(\Phi_{p^2})$ exactly for $p\in\{2,3\}$, and any finite set of primes can be handled the same way.

His README asks, as an open question "(not checked)", whether the Habiro ring or another completion of $\mathbf Z[q]$ has a nonzero element divisible by every $\Phi_{p^2}$ ([README L47][lu-r43]). It does not, as long as the completion maps injectively to $\mathbf Z[[q-1]]$. The internal review gives the same answer for the Habiro ring from Habiro's theorem on evaluation at roots of unity (*CONSTRUCTIONS L72* *(private archive)*). The proof below was found independently. It uses only the expansion at $q=1$, it needs the divisibility at infinitely many primes and not at all of them, and it covers every completion that embeds in $\mathbf Z[[q-1]]$.

**Proposition.** Let $g\in\mathbf Z[[x]]$, $x=q-1$. If $\Phi_{p^2}(1+x)$ divides $g$ in $\mathbf Z_p[[x]]$ for infinitely many primes $p$, then $g=0$.

*Proof.* $\Phi_{p^2}(1+x)=\Phi_p((1+x)^p)\equiv\Phi_p(1+x^p)\equiv x^{p(p-1)} \bmod p$. Suppose $g\ne0$ and let $c_jx^j$ be its lowest nonzero term. Take a prime $p\nmid c_j$ with $p(p-1)>j$ at which the divisibility holds, say $g=\Phi_{p^2}(1+x)\,h$. Reducing modulo $p$ gives $\bar g=x^{p(p-1)}\bar h$, which is zero or of order above $j$. But $\bar g$ has the nonzero coefficient $\bar c_j$ at $x^j$. $\square$

**Corollary.** Let $D:\mathbf Z[q]\to\mathbf Z[[q-1]]$ be a derivation with $\Phi_{p^2}\mid D(\Phi_{p^2})$ for infinitely many primes $p$. Then $D=0$. The same holds for derivations into the Habiro ring.

*Proof.* $D=g\cdot d/dq$ with $g=D(q)$. Put $P=\Phi_{p^2}(1+x)$. It is congruent to $x^{p(p-1)}$ modulo $p$ with constant term $\Phi_{p^2}(1)=p$, so it is an Eisenstein polynomial. It is therefore irreducible, and by Weierstrass preparation $\mathbf Z_p[[x]]/(P)\cong\mathbf Z_p[x]/(P)$ is a domain, so $P$ is prime in $\mathbf Z_p[[x]]$. Its derivative is a nonzero polynomial of smaller degree, hence its own remainder under Weierstrass division, so $P\nmid P'$. Thus $P\mid gP'$ gives $P\mid g$, and the Proposition gives $g=0$. For the Habiro ring, compose with its map to $\mathbf Z[[q-1]]$. That map is injective: an element of the Habiro ring is determined by its power series expansion at a root of unity (Habiro, *Cyclotomic completions of polynomial rings*; I checked the abstract for this statement and did not re-read the proof). $\square$

**Where the hypothesis is empty.** Over $\mathbf Q[[q-1]]$ each $\Phi_{p^2}$ is a unit, because its constant term is $p$. Over $\mathbf Z[[q]]$ it is a unit as well, because its constant term is 1. Only an integral completion at $q=1$ sees the condition, and there the answer is no. `chris_qint` checks the Eisenstein shape for $p\le11$, the divisibility of Taylor coefficients for a multiple of $\Phi_4\Phi_9\Phi_{25}$ (constant term 30), and the sharpness example.

So the dichotomy in the README closes on one side: the truncating operator cannot be a derivation on the Habiro ring either. It must be a non-derivation, as he suggests (a Frobenius-twisted operator of Buium type), or use an archimedean structure.

### 4.4 Relation to our results and to the Kodaira–Spencer remark

- **Our integer obstruction, B373.** [B373](../../wiki/pages/10-verified-building-blocks.md#b373-the-integer-log-jet-detects-support-at-a-height-cost) shows that any map $\Delta$ on positive integers that satisfies the Mason identity is $\Delta(n)=n\Delta(1)$, with zero Wronskian. Lui's $q$-deformation escapes that rigidity, since $[a]+q^a[b]=[c]$ is an honest additive identity. The escape costs canonicity: additive maps are so plentiful that (Trunc) and (NV) are free and (Ar) is everything, while derivations are so rigid that they cannot truncate. The two results bracket the same gap.
- **B511.** Both say that compatibility with Frobenius at all primes at once is very restrictive on algebraic carriers.
- **The remark on differentials.** The remark quoted in §2.5 asks for a base that supports differentials. Lui's theorem and the Corollary show that a $q$-direction on $\mathbf Z[q]$ or on the Habiro ring cannot supply a derivation that truncates at infinitely many primes. That is useful negative guidance and nothing more.

### 4.5 Claim table

| ID | Claim | Source | Verdict | Basis |
|---|---|---|---|---|
| L1 | Builds on Lean 4.36.0 and Mathlib v4.36.0 with no `sorry` and standard axioms only | [README L3][lu-r3] | VERIFIED | Build and kernel walk, §1 |
| L2 | Arithmetic of $[n]_q$: exact addition, cyclotomic factorisation, sizes $n$ and $\operatorname{rad}n$, dropped part | [README L7][lu-r7] | VERIFIED | Formal; recomputed for $n\le60$ |
| L3 | Buium's $\delta_p$ inside $\mathbf Z[q]$ and the additivity defect | [README L8][lu-r7], [`delta`][lu-delta] | VERIFIED | Formal; statement read |
| L4 | "Conditional abc is proved" | [README L9][lu-r9], [`qabc_conditional`][lu-qabc] | QUALIFIED | §4.2 |
| L5 | For $d/dq$, $2W(1)=abc$ | [`two_mul_wr_derivative_eval_one`][lu-two] | VERIFIED | Formal; recomputed, $c\le40$ |
| L6 | A derivation of $\mathbf Q[q]$ killing every $\Phi_{p^2}$ to first order is zero | [`no_frobenius_killing_derivation`][lu-nogo], [README L10–L12][lu-r10] | VERIFIED | Formal; sharpness shown in §4.3 |
| L7 | A Leibniz $D$ killing the dropped factors satisfies (Trunc) | [`trunc_of_kills_dropped`][lu-trunc] | VERIFIED | Formal; the converse holds too, §4.2 |

## 5. Target 3b: Elura172

### 5.1 What Z3 proves, against what the prose claims

The file [`proofs_z3/verify_theorems.py`][el-z3] builds nine pairs (axioms, goal) and asks Z3 whether the axioms are satisfiable and the negated goal is not. All nine replay. The stage [`elura_z3`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1967-L2048) then inspects every formula: none has a quantifier or an uninterpreted function, the unknowns are integer, real or Boolean scalars, and no theorem has more than 18 of them. It also deletes axioms one at a time to find a minimal core, and confirms that each core axiom is needed.

| Script | Prose claim | What the solver is given | Core / axioms |
|---|---|---|---:|
| [thm1][el-t1] | Orbit-balance no-go for divisible flows | Integers with $m=(\lvert m\rvert+1)k$; goal $m=k=0$. The cocycle identity and the divisibility of the monoid are in the docstring | 4 / 4 |
| [thm2][el-t2] | Beauville–Laszlo coweight invariant | Fixed values for twelve valuations and four linear equations; goal $k_1=k_2$ | 10 / 14 |
| [thm3][el-t3] | Simplicial cocycle identity and support inclusion | Four Booleans and real multipliers on one 2-simplex | 5 / 6 |
| [thm4][el-t4] | Real and quaternionic dichotomy on the twistor line | Polynomial identities for the antipodal map in real coordinates | 2 / 3 |
| [thm5][el-t5] | Arakelov–twistor invariance "by the Artin–Whapples product formula" | A linear identity. The product formula is two of the axioms; without them the goal fails | 7 / 7 |
| [thm6][el-t6] | Why clock and $\delta_p$ Wronskians fail for abc | Reals with $a+b=c$, $ax+by=cz$, $ax^2+by^2=cz^2$; goal $x=y=z$ and three polynomial identities for $\delta_3,\delta_5$ | 6 / 9 |
| [thm7][el-t7] | "Dedekind's conjecture follows unconditionally" from Artin | Five characters with integers $0\le m_i\le d_i$, $m_0=1$, and orders $\ge0$ at the nontrivial characters, which is Artin holomorphy assumed; goal $\operatorname{ord}\zeta_K-\operatorname{ord}\zeta_k\ge0$ | 11 / 18 |
| [thm8][el-t8] | Exactly two Kottwitz strata for $\mathrm{GL}_2$, $\mu=(1,0)$ | Integers $2\lambda_1,2\lambda_2$ with $\lambda_1\ge\lambda_2$, $\lambda_1\le1$, $\lambda_1+\lambda_2=1$ | 3 / 3 |
| [thm9][el-t9] | Brauer–Hasse coupling of basic strata | Six bits with even sum; goal: a parity statement. Six of the eight axioms are unused | 2 / 8 |

**Reading.** Each script is a correct small fact. In each case the geometry is in the hand-written axioms and the docstring, and the solver never sees a shtuka, a stack, a number field or an L-function. So the following descriptions are **REFUTED** as descriptions: "9 universal formal proofs" ([README L37][el-r37]), "A Machine-Verified Candidate Theory" ([title][el-m1]) and "zero unverified axioms" ([README L4–L5][el-r4]). The axioms are unverified by construction: they are the hypotheses handed to the solver. Theorem 1 shows what this costs: its own example is false (§5.2), and its check passes.

- **thm5** ([monograph L94][el-m94]): QUALIFIED. Z3 checks that a degree is invariant *given* the product formula. It does not prove the product formula.
- **thm7** ([monograph L107][el-m107]): QUALIFIED. That Artin's conjecture implies Dedekind's is classical. The script encodes only the last line of that argument. The decomposition of the induced character, the factorisation of the zeta function and Artin holomorphy are assumptions.
- The monograph's own caveat is accurate: a definition "is a **stage**, not by itself a proof of ERH, Artin, $abc$, or Vojta" ([L104][el-m104]).

### 5.2 Symbolic and numeric claims

Checked in [`elura_core`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1881-L1964).

- **Theorem 1 and its first corollary** ([L26–L36][el-m29], [scaling group, L57][el-m57]): **REFUTED** as applied (E11). The theorem assumes a divisible commutative monoid and names $(\mathbf Q_{>0},\cdot)$ as an example. The monograph's own scaling group is that monoid. It is not divisible, since 2 has no square root, and the proof needs a root $u^n=t$. The corollary states $\operatorname{ord}_{V(p)}(\det\alpha_t)=0$. It fails: $\alpha_t=2^{v_2(t)}$ on the trivial line satisfies the cocycle identity, because scaling fixes integer coefficients, and its order along $V(2)$ is $v_2(t)$, which is 1 at $t=2$. The theorem is true for a monoid with no nonzero homomorphism to $\mathbf Z$, such as $(\mathbf R_{\ge1},\cdot)$. The counterexample is from the internal review (*CONSTRUCTIONS L125* *(private archive)*); `elura_core` re-checks its ingredients.
- **Resultant formula** ([L80][el-m80]): $\operatorname{Res}_x(x^v-\alpha,\,x^u-\beta)=(-1)^v(\beta^{v/d}-\alpha^{u/d})^d$ with $d=\gcd(u,v)$. **VERIFIED** on 125 integer cases with an independent determinant routine.
- **Sign erratum** ([L85][el-m85]): the monograph prints $\operatorname{Res}(Q^a-p,\,Q^{na}-p)=-p(p^{n-1}-1)$. By its own formula and by direct computation for $p\in\{2,3,5,7\}$ and $n\in\{2,3,4\}$ the value is $+p(p^{n-1}-1)$. **REFUTED** as printed. The statement about the prime support is unaffected. The internal review found the same sign independently (*CONSTRUCTIONS L137* *(private archive)*).
- **Degree balance**: the cancellation of the clock phase is the product formula and nothing more. With an archimedean size that is not the norm, the balance fails.
- **The $\delta_p$ Wronskian** ([L40–L51][el-m40]): the identity $a^p\delta_p(b)-b^p\delta_p(a)=ab(a^{p-1}-b^{p-1})/p$ holds (checked for $p=3,5,7$). The stated growth $(p+1)\log c$ is the generic rate; at $a=1$ the exponent is $p$. The internal review notes this.
- **Level 11, traces** ([L98][el-m98], [script][el-tr]): $a_p(E)=c_p(f_{11})$ holds at all 46 primes below 200, by exhaustive point counts on the minimal model against the eta product. The monograph lists the supersingular primes below 200 as 19, 29 and 199. The list is 2, 19, 29, 199, since $a_2=-2$; the author's own script prints all four and asserts only that 19 and 29 are present. **QUALIFIED** (E8). The internal review found the omission (*CONSTRUCTIONS L155* *(private archive)*). My draft had missed it, because my check began at $p=5$.
- **Level 11 and thm9.** Every elliptic curve over $\mathbf Q$ has infinitely many supersingular primes (Elkies; cited from memory). So this set is not the ramification set of one quaternion algebra, and the parity statement of thm9 concerns six bits, not this set. The internal review makes the same point.
- **Level 11, functional equation** ([L98][el-m98], [test][el-fe]): the script computes $\Lambda(E,s)$ as a Mellin transform of the $q$-series, with no functional equation in the integrand, and asserts $\lvert\Lambda(s)-\Lambda(2-s)\rvert<10^{-11}\lvert\Lambda(s)\rvert$ at three points and $L(E,1)=0.2538418608559$ to $10^{-11}$. It passes on replay. `elura_core` recomputes both independently: the defect is below $2\times10^{-15}$ at five points, and $L(E,1)=0.2538418608559=\Omega/5$ with $\Omega$ from an AGM. **VERIFIED** as numerics (E9). The file also holds a dead stub of the same name ([stub][el-stub]), which misled my first reading; the internal review pointed to the working test. The numerics confirm a classical fact about 11a1 and involve no shtuka.
- The README header prints a directory of its author's machine. It is not reproduced here.

### 5.3 Is any geometric or Arakelov mechanism substantive?

No. The "absolute degree" is the classical arithmetic degree of a principal divisor, and its invariance is the product formula. The four no-go statements are elementary: monoids with no nonzero map to $\mathbf Z$ have balanced orbit sums; three collinear conditions force equal exponents; a degree count for $\delta_p$; and the identity $[a+b]_q-[a]_q-[b]_q=(q^a-1)[b]_q$, which is Lui's exact addition. Where they are true they do not constrain any obligation of ours.

### 5.4 Claim table

| ID | Claim | Source | Verdict | Basis |
|---|---|---|---|---|
| E1 | The nine Z3 checks pass | [README L37][el-r37] | VERIFIED | Replay with Z3 5.5.0 |
| E2 | "9 universal formal proofs"; "machine-verified candidate theory"; "zero unverified axioms" | [README][el-r4], [title][el-m1] | REFUTED | §5.1: quantifier-free scalar facts under assumed axioms |
| E3 | thm5: invariance by the product formula | [L94][el-m94] | QUALIFIED | The product formula is an axiom |
| E4 | thm7: Dedekind follows "unconditionally by Z3 proof" | [L107][el-m107] | QUALIFIED | Toy encoding of a classical implication |
| E5 | Collision resultant formula | [L80][el-m80] | VERIFIED | 125 cases |
| E6 | $\operatorname{Res}(Q^a-p,Q^{na}-p)=-p(p^{n-1}-1)$ | [L85][el-m85] | REFUTED | Wrong sign |
| E7 | thm1–thm4, thm6, thm8, thm9 as encoded | [script][el-z3] | VERIFIED | Replay, minimal cores |
| E8 | $a_p(E)=c_p(f_{11})$ for $p<200$; supersingular primes 19, 29, 199 | [L98][el-m98] | QUALIFIED | Traces verified at 46 primes; the list omits 2 |
| E9 | Functional equation of $\Lambda(E,s)$ and $L(E,1)$ to $10^{-11}$ | [L98][el-m98], [test][el-fe] | VERIFIED | Replayed; recomputed independently |
| E10 | Rust experiment | repository | UNVERIFIED | Not run |
| E11 | Theorem 1 with the example $(\mathbf Q_{>0},\cdot)$; vertical-leg collapse for the scaling group of the monograph | [L26–L36][el-m29], [L57][el-m57] | REFUTED | The monoid is not divisible; $\alpha_t=2^{v_2(t)}$ |

## 6. Cross-map to the three obligations

Definitions: [`OBL-THETA-ABS` and `OBL-PET-REP`](../coach_reviews/review_01_carbon_20261212.md#L126-L129), [`OBL-BOOKER-LAGUERRE`](../coach_reviews/review_01_carbon_20261212.md#L130-L131). The first clause of `OBL-PET-REP` is read in its corrected primal form ([active erratum](ACTIVE_ERRATA.md#L7)).

| Obligation | Dexter | Brox | Lui | Elura172 |
|---|---|---|---|---|
| `OBL-THETA-ABS`: a nonzero $x\in I_{m_n}(v)$ with $\frac1{m_n}\log\lVert x\rVert\le\delta h(v)+C(n,\delta)$ | No archimedean datum. Detects higher unramified contact prime by prime and does not bound it. His tower example is our depth-$n$ wall. **No contribution.** | Opposite polarity: no short vector in a rank-two lattice. BN-01 and BN-02 name the same gap; AHE31 is the S1b exchange. **No contribution.** | (Ar) is this missing size estimate, placed as a hypothesis. Derivations cannot supply it. **No contribution.** | None. |
| `OBL-PET-REP`: $\delta_f\ge C_\epsilon^{-1}N^{-1-\epsilon}$ and $\mu(L_S)\le N^\epsilon$ | None. | By (3.3), Milestone 2 at $\delta$ gives the first clause at $\epsilon=\delta/(2-\delta)$. The converse fails. No analogue of the covering clause. The exact Frey grid is a test bench for the clause. **A dictionary and a tool, no proof.** | None. | None. |
| `OBL-BOOKER-LAGUERRE`: $\liminf\tau_{n_k,r}^{1/n_k}\le1$ at 41959 | None. | BN-10 is the general positivity gap. **No overlap.** | None. | thm7 is unrelated to entirety. |

## 7. Gate C verdict: 0/6

Anchors as in the [strength ledger](../../STRENGTH_LEDGER.md#L18-L23); counts as in [STATUS](../../STATUS.md#L9).

| Anchor | Movement | Why |
|---|---|---|
| `ANCHOR-ABC` | none | Dexter: an exact reformulation of one orbit discrepancy, with the bound open. Brox: Milestone 2 is open and stronger than its target; the census is finite. Lui: (Ar) is assumed. |
| `ANCHOR-AXD` | none | By (3.3) Milestone 2 would imply $m_f\ll N^{2+\epsilon}e^{\delta h_F}$. It is not proved. |
| `ANCHOR-ERH` | none | BN-10 is a problem statement. |
| `ANCHOR-ARTIN` | none | As above. Elura172's thm7 assumes Artin holomorphy. |
| `ANCHOR-DED` | none | Elura172's thm7 does not prove the implication it names, and the implication alone would not move the anchor. |
| `ANCHOR-GEOM` | none | Nothing in the four repositories addresses it. |

No concrete benchmark is closed. `K_qual = 21` and `K_exact = 28` are unchanged.

## 8. Dual List

### List B: proved, independently verified or computed here

1. **[computed] Custody.** Four commits, four tree hashes, file counts, ten file digests and four branch pins match. The Brox delta is one documentation commit.
2. **[computed] Formal receipts.** Lui: 48 kernel constants, 42 theorems and 6 definitions, on the three standard axioms. Dexter: 33 Lean files, 596 theorem constants, standard axioms. Negative controls are flagged.
3. **[computed] Dexter's transfer algebra.** Rows of $v^{m-1}$, least multiplier $p^{m-1}$ in 60 cases, first-pair minimum $p^{m-1}$ or $p^{\lfloor m/2\rfloor}$, product formula (7) on $R_{163}\otimes R_{181}$ with the integers 29,503 and 5,340,043.
4. **[computed] Ghost criterion on points.** 144 jets over $\mathbf Z_p$ satisfy it; two mutations are rejected in all 10 generic cells.
5. **[derived] [computed] The mark is a depth.** Test (6) is $\operatorname{depth}_p([N_p]A)\ge m$, equal to the valuation of the divisibility sequence at the rank of apparition plus $v_p(N_p/r_p)$. Confirmed at 106 primes of 37a1 (higher contact only at 179 and 593), at 163 and 181 on the fixed cubic, and on the 53-adic family (depths 1, 2, 3, 4, 2).
6. **[computed] Failure at conductor primes.** Five examples, multiplicative and additive, CM and non-CM.
7. **[computed] Frobenius fields.** One field for the CM cubic. For 11a1 and 37a1, 29 and 31 fields with $\mathbf F_2$-ranks 23 and 22 for $p<200$.
8. **[computed] Dexter's tower.** Norms $64/15$, $32/15$, $16/15$; the saving $n\log2$ is at most the cost $(n+1-2^{-n})\log2$.
9. **[computed] Brox's sizes.** Both certified examples to 12 digits; identity (3.1) to 30 digits; the near-CM family of AHE3 for $n\le10^5$; AHE31; AP192 for $p\in\{3,5,7\}$, $n\le3$.
10. **[derived] The reduction.** Milestone 2 is equivalent to (3.2) and implies $(2-\delta)h_F\le\log N-\log2\pi+C$. On the Frey locus over $\mathbf Q$ this is AHE5, re-derived.
11. **[derived] The dictionary.** (3.3) and (3.4), given the two internal identities and Manin constant 1.
12. **[computed] Controls and sweep.** $\alpha\in\mathbf Z$ for ten CM models; 569 curves with $d_E\le\tfrac12$ and no visible repulsion from zero.
13. **[computed] The Frey census.** Brox's exact grid agrees with the node residues on 319,076 triples. His complete decision is reproduced in every count to height $2^{20}$ by an independent sparse enumeration, and to $2^{15}$ by exhaustive evaluation. Extended here to $2^{22}$ and $2^{24}$: 5,347,384,910,856 triples, 3,600 with an interior lift, 1,112 of negative size, and the same minimum.
14. **[computed] Resonance against quality.** 240 of the 267 negative sizes up to $2^{20}$ have a positive trivial bound and are negative through $d_E$ alone. Least constants on the whole range: $C(0)\ge7.27$, $C(\tfrac12)\ge5.01$, $C(1)\ge4.28$, $C(2)\ge3.53$.
15. **[computed] Frey stress test.** Twelve curves, seven beyond $2^{20}$; $s(U)<0$ on those seven, down to $-10.63$; $A\,c/(1+\log(c^2/ab))\in[13.39,19.56]$.
16. **[derived] [computed] Lui's conditional theorem.** For $D=g\,d/dq$: (Trunc) holds exactly when $\operatorname{qcof}(a)\operatorname{qcof}(b)\operatorname{qcof}(c)\mid g$, and the hypotheses force $c^{1-\varepsilon}\le2K$. An additive witness makes (Ar) the statement $c^{1-\varepsilon}\le K\operatorname{rad}(c)$.
17. **[derived] The Habiro no-go.** Proposition and Corollary of §4.3, with the sharpness example. Independent of the internal review's proof.
18. **[computed] Elura172.** Nine replays with minimal cores, all quantifier-free; resultant formula in 125 cases; the sign erratum; the ingredients of the counterexample to Theorem 1; at level 11 the traces at 46 primes, the list 2, 19, 29, 199, the functional equation and $L(E,1)$.

### List A: open, refuted, qualified or unverified

1. **REFUTED (E2).** The descriptions "9 universal formal proofs", "machine-verified candidate theory" and "zero unverified axioms".
2. **REFUTED (E6).** The sign of the resultant at monograph L85.
3. **REFUTED (E11).** Theorem 1 for the positive rationals and the vertical-leg collapse for the monograph's scaling group. First recorded by the internal review.
4. **QUALIFIED (D2, D6, D8).** Dexter's classification and special-fibre formulas rest on paper arguments. The sufficiency gluing is a sketch. Our point test covers the constant-Frobenius slice only. The count (4) and one table column were replayed, not recomputed.
5. **QUALIFIED (D10).** The radical "recovery" is a re-encoding of valuation.
6. **QUALIFIED (X4, X6, X12).** Milestone 2 is open and stronger than its target. AHE30 was not re-derived. The fixed-field case of AHE5 was read only.
7. **QUALIFIED (L4).** The conditional abc theorem is vacuous for derivations and a restatement for additive maps.
8. **QUALIFIED (E3, E4, E8).** The product formula and Artin holomorphy are axioms; the printed list of supersingular primes omits 2.
9. **UNVERIFIED (D13, X9, X10, X16, E10).** JET-RIGIDITY; A45; E27; the rest of the H line; the Rust experiment. Also read only: CP-082.
10. **OPEN, and claimed open by their authors.** Dexter's bound $\sum_{r_p=n}k_p\log p=o(n^2)$. BN-01 to BN-10, Milestone 2 among them. Whether $d_E\ne0$ for every semistable non-CM curve (Brox, AHE3). An irrationality measure for $f(L/H)$ against shadow fractions (Brox, AHE14). Whether an operator that is not a derivation can truncate with archimedean control (Lui).
11. **OPEN, raised here.** How fast the least size falls with the height: the record did not move between $2^{20}$ and $2^{24}$. Whether $d_E$ is equidistributed off the Frey locus; the sweep covers 569 curves only.
12. **Limits of this audit.** One reviewer, paper level, nothing formalised. The census values are double precision with stated margins; Brox's are interval-certified. Identity (3.3) uses two internal identities that were not re-audited here; the corrected Petersson statement has a third-family verification (row T2-C07, cited in §3.4). The internal notes of §1 were compared, not audited. Cited from memory and not re-read: Alfes–Griffin–Ono–Rolen; Stewart–Tijdeman; Elkies; the absence of a known polynomial Szpiro bound. For Habiro's theorem only the abstract was checked.

## 9. Verifier and run receipts

File: [`attacks/checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py), SHA-256 `6bc2ce13051b344edc7b1589e3c521d518675293c4aa4dc0f8087af27935be8d`. It uses the Python standard library; `mpmath`, `z3`, `gp`, the clones and the Lean toolchains are detected at run time, and a stage that lacks its tool reports a skip. The exit status is 0 only if no check fails and no planted mutation goes undetected.

| Stage | Checks | Mutations caught | Seconds | Content |
|---|---:|---:|---:|---|
| [`custody`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L2054-L2090) | 28 | 4 | 0.0 | Pins, trees, file digests, branch pins |
| [`dexter_rows`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L308-L398) | 405 | 21 | 0.2 | Row algebra, multipliers, tensor ring |
| [`dexter_ghost`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L404-L507) | 4 | 4 | 0.0 | Ghost criterion on 144 sampled jets |
| [`dexter_mark`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L524-L633) | 132 | 4 | 0.1 | Mark test, depth law, 53-adic family |
| [`dexter_bad`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L677-L754) | 17 | 3 | 0.0 | Conductor primes |
| [`dexter_sol`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L777-L808) | 6 | 1 | 0.0 | Frobenius fields against B511 |
| [`dexter_ksheight`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L814-L832) | 20 | 1 | 0.0 | Tower norms and discriminant cost |
| [`brox_size`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L926-L1006) | 17 | 9 | 12.6 | Certified sizes, AHE3 family, AHE31, CM controls |
| [`brox_frey`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1075-L1162) | 18 | 3 | 5.7 | Ten certified Frey intervals, twelve stress curves |
| [`brox_grid`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1291-L1399) | 12 | 2 | 7.0 | Exhaustive Frey grid to $2^{12}$, progression of AHE14 |
| [`brox_shadow`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1402-L1447) | 11 | 2 | 14.1 | Sparse exact decision to $2^{20}$ (AHE21) |
| [`brox_sweep`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1450-L1507) | 6 | 0 | 78.1 | 569 optimal semistable curves, $N\le600$ |
| [`brox_ap192`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1520-L1610) | 8 | 3 | 0.3 | Kummer order formula |
| [`chris_qint`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1719-L1801) | 11 | 2 | 4.1 | q-integers, vacuity, no-go in $\mathbf Z[[q-1]]$ |
| [`elura_core`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1881-L1964) | 26 | 5 | 0.7 | Resultants, sign, Theorem 1, level 11 |
| [`elura_z3`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L1967-L2048) | 31 | 9 | 1.1 | Replay, quantifier scan, minimal cores |
| [`lean_receipts`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L2148-L2206) | 70 | 1 | 424.3 | Compiles both Lean developments, walks axioms |
| [`hygiene`](../checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py#L2212-L2231) | 1 | 1 | 0.0 | Privacy scan of the script itself |
| **Total** | **823** | **75** | **548.3** | 0 failed, 0 missed, 0 skipped |

**Host.** A remote Linux CPU host with 8 virtual cores, shared with other jobs: Python 3.12.3, mpmath 1.3.0, Z3 5.5.0, PARI/GP 2.15.4 with its elliptic-curve database, Lean 4.36.0 and 4.24.0. Nothing was computed inside this checkout, and no external repository was cloned into it.

**Replay.** Copy the script to a compute host as `check.py`. `python3 -B check.py` runs the standalone stages. With the four clones under `DIR` (`<name>.git` bare and `<name>/` exported) and the Lean toolchains under `LEAN`, the full run is `python3 -B check.py --ext-root DIR --lean-root LEAN --lean-all --sweep 600`. The log and the JSON tally of the final run have SHA-256 `a1a59908e0788b1d51f02299c39ba05a78bb05392370aec8d7da4b54f89fcdbc` and `ccd4acce6a8b1b829965dbbb4ed2bb203d909a14c75e8751e3508bfaf7035897`; they are kept outside the repository.

**Further runs of the same file.**

| Command | Result | SHA-256 of the log |
|---|---|---|
| `--stage brox_grid --grid 32768` | 20,403,334 triples evaluated one by one; 32 negative sizes, the same set as the sparse route; 415 s | `935b9446191ff9ff2f716876856f6e32b81767ef4bd945d47416128a32af49f9` |
| `--stage brox_shadow --shadow 4194304` | The row $2^{22}$ of §3.5; 95 s | `16751b1d09bb4050716a545e7ce67c6a11012ed1462abb8a0efc55a1d2b02e20` |
| `--stage brox_shadow --shadow 16777216` | The row $2^{24}$ of §3.5; 666 s | `c7d3584c94b611a6a3947491b250cbd69f4ded9d2157875b40f68d62d6c4b18b` |

**Hygiene of the deliverables.** The `hygiene` stage takes `--deliv FILE…`. The repository's pre-flight gate (`tools/land_result.py --preflight`) is run on the same files with its whole-wiki step skipped, as the brief requires. Both results are recorded in the hand-off, since a report cannot certify its own final bytes. Work inside this checkout was limited to assembling this file, link checks, the scoped dry run of the inbox entry and those gates.

## 10. Attribution and disclosures

**Results of the external authors.** Cole Dexter: the jet transfer classification (1), the canonical maps and (2), the special-fibre formulas (3)–(5), the mark test (6), the product formula (7), the tower example and the 53-adic table. José Brox and his specialist lines: the arithmetic Hodge extension, its size formula and certified examples, the Milestone 2 reduction, the near-CM family (AHE3), the Frey bridge (AHE5), the exact grid, the exterior exclusion and the sparse decision method (AHE14, AHE15, AHE21), AHE30 and AHE31, AP192, the register of ten bottlenecks. Chris J. Lui: the q-integer development, `qabc_conditional`, the identity $2W(1)=abc$ and the no-go theorem over $\mathbf Q[q]$. Elura172: the collision resultant formula, the nine Z3 encodings and the level-11 numerics.

**Results of the concurrent internal review** (`history/external-mining-20261212/`), used here with credit: the counterexample to Elura172's Theorem 1, the missing prime 2, and the pointer to the working functional-equation test. Found there and here independently: the sign of the resultant, the reading of the radical as that of a chosen set, the negative answer to the Habiro question, and the consequence of AHE5.

**Results of this audit.** The reading of the mark test as a depth, and the depth law. The $\mathbf F_2$-rank remark against B511. Identities (3.1), (3.2) and (3.4), and (3.3) as the link from Brox's size to the primal Petersson minimum. The independent replication of Brox's census, its extension beyond $2^{20}$, the split of the negative sizes into resonance and quality, the CM controls, the sweep and the stress test. The vacuity analysis of `qabc_conditional` for derivations. The Proposition and Corollary of §4.3. The minimal cores of the nine encodings.

**Literature.** Borger; Buium and Buium–Simanca (arithmetic jets); Serre–Tate and Katz (canonical lifts), as cited by Dexter. Bost–Künnemann (sizes of extensions), as cited by Brox. Česnavičius (Manin constant in the semistable case), through our B01 audit. Habiro, *Cyclotomic completions of polynomial rings* (abstract checked). Alfes–Griffin–Ono–Rolen (Weierstrass mock modular forms); Stewart–Tijdeman; Elkies (supersingular primes); cited from memory. Renes–Costello–Batina (complete addition law), used in the verifier. Scholze's MathOverflow answer, through our captured text.

**Internal documents used and not audited here.** [The corrected Petersson statement, the Frey model and the abc equivalence](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L161-L167) and its [table](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L171-L175); [the Wave 18 identity](../wave-18/astra_w18_josebrox_a8adec0_audit.md#L150); [the captured remark and candidate matrix](carbon_w20_ext_november_unused_ast_scholze_ks_and_ruachtov.md#L120-L131); [the Lane 4 note](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L209-L213); [the third-family verification of the corrected statement](carbon_w20_crossfamily_audit_716421e_a515b6f_af0a62b_62b18b3.md#L77); the internal notes listed in §1. All but the Wave 18 audit were committed after dispatch.

**Concurrent work not used.** Another seat was drafting a verifier that touches Dexter's transfer rows and a later pull request of Brox. I read its header only and used nothing from it.

**Reading discipline.** The ledger, the status file, the wiki and the internal notes were read through the standing line filter. No ledger diff was taken. External repository content was treated as data.

## 11. Completion record

```yaml
completion_record:
  proved: "(i) If g in Z[[q-1]] is divisible in Z_p[[q-1]] by Phi_{p^2}(q) for infinitely many primes p, then g = 0; hence a derivation Z[q] -> Z[[q-1]], or into the Habiro ring, with Phi_{p^2} | D(Phi_{p^2}) for infinitely many p is zero. (ii) For semistable E/Q: s(U_E) = log N + log d_E - 2 h_F - log pi; Milestone 2 at (delta, C) is equivalent to (2 - delta) h_F + log(1/d_E) <= log N - log pi + C and implies (2 - delta) h_F <= log N - log 2pi + C; on the optimal curve exp(s(U_E)) = 4 pi N d_E delta_f with delta_f the primal Petersson minimum. (iii) For D = g d/dq on Z[q] and coprime a + b = c: (Trunc) holds iff qcof(a) qcof(b) qcof(c) divides g, and (Trunc), (NV), (Ar) together force c^(1 - eps) <= 2K. (iv) Computed: Brox's complete decision of negative sizes on the semistable Frey grid is reproduced in every count to height 2^20 and extended to 2^24. Paper level, with the finite parts machine-checked."
  open_assumptions: "No universal closure is claimed or approached. Dexter's classification rests on paper arguments for its geometric steps. Milestone 2 is open and even d_E != 0 is unproved in general. Item (ii) uses the internal identities delta_f = area / (4 pi^2) and m_f = N L_f / (2 pi A) with Manin constant 1, not re-audited here (the first has a third-family verification, row T2-C07). The Habiro case of (i) uses Habiro's injectivity into Z[[q-1]]; only the abstract of his paper was checked. The census values of (iv) are double precision with stated margins and rest on the exterior exclusion of AHE14, re-derived here."
  refuted: "Elura172: the descriptions '9 universal formal proofs', 'machine-verified candidate theory' and 'zero unverified axioms'; the sign of Res(Q^a - p, Q^(na) - p) at monograph L85; Theorem 1 for the positive rationals and the vertical-leg collapse for the monograph's scaling group (counterexample alpha_t = 2^(v_2 t), first recorded by the internal review). As mechanisms: the least transfer multiplier as a reconstruction of the radical (it is p^(m-1) for every curve and point); derivations as truncating operators on Z[q], Z[[q-1]] and the Habiro ring. Corrected in this audit's own draft: the supersingular list of 11a1 below 200 is 2, 19, 29, 199."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — substantive cross-family audit exposing key qualifications and defects in all four repositories, an independent replication and extension of Brox's Frey census, one exact dictionary from Brox's size to OBL-PET-REP and one no-go for the Habiro ring; no obligation moves."
  audit_needed: "Section 4.3 (Weierstrass-division step and Habiro's injectivity theorem); identity (3.3) against the corrected Petersson statement of a515b6f; the overlap table of section 1, since the internal notes were compared and not audited; Dexter's sufficiency gluing, only if (1) is to be relied on."
  next_attack: "Use the sparse Frey decision as a test bench: push it past 2^24 with interval arithmetic, record the growth of the least size against h_F, and test whether resonances (small d_E at ordinary quality) keep forcing the constant; if they stop, BN-07 reduces in practice to the first clause of OBL-PET-REP and the route can be filed as a reformulation."
  deliverables_sha256:
    report: "attacks/wave-20/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura.md c859211ee4ff681a074f300e5dccef88c0e3170d50767040c6d9eb3f3b6c471c"
    verifier: "attacks/checks/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura_check.py 6bc2ce13051b344edc7b1589e3c521d518675293c4aa4dc0f8087af27935be8d"
    inbox: "wiki/inbox/*_fable52-w20_ext-audit-dexter-brox-chrisjlui-elura_*.md f34a5a9d6940b9a81d54b9025025e62a25d80d972b5364c2852b00db55c80e3b"
```

**Seal convention.** The verifier value is the SHA-256 of the file. The `report` and `inbox` values are the SHA-256 of the file's UTF-8 bytes after the 64-digit values on its own `report` and `inbox` lines are replaced by 64 zeros. The inbox file name is assigned at submission, and the pattern matches exactly one file. The plain file digests of all three deliverables are in the hand-off.

## Appendix A. Permalink index

[dx]: https://github.com/cole-dexter/absolute-shtuka/tree/8592013ab8c487141ec169e5a56f1f6f064f9534
[dx-readme29]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/README.md?plain=1#L29
[dx-readme34]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/README.md?plain=1#L34-L40
[jt3]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L3
[jt9]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L9
[jt13]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L13-L18
[jt20]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L20-L30
[jt32]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L32-L44
[jt46]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L46-L58
[jt65]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L65
[jt67]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L67
[jt91]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L91-L126
[jt128]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L128-L134
[jt136]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L136-L144
[jt147]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L147
[jt149]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L149
[jt152]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L152-L171
[jt170]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-TRANSFER.md?plain=1#L170
[dx-rig]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/JET-RIGIDITY.md?plain=1#L1-L16
[dx-witt]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/jets/WITT-COMPARISON.md?plain=1#L7-L16
[ksh23]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/deformation/KS-HEIGHT.md?plain=1#L23
[ksh31]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/deformation/KS-HEIGHT.md?plain=1#L31
[ksh70]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/deformation/KS-HEIGHT.md?plain=1#L70-L85
[hks69]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/deformation/HIGHER-KS.md?plain=1#L69-L82
[dx-noncm]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/research/orbits/NON-CM.md?plain=1#L1-L14
[dx-formal]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/formal/README.md?plain=1#L49
[dx-lean]: https://github.com/cole-dexter/absolute-shtuka/blob/8592013ab8c487141ec169e5a56f1f6f064f9534/formal/JetTransfer.lean
[bx]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/tree/a26553bc902baaeecc984869e18ca43cecc0be38
[bx-cmp]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/compare/a8adec04d058dcc97df31891845b288eeced5bef...a26553bc902baaeecc984869e18ca43cecc0be38
[bx-ir]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/INDEPENDENT_RESEARCH.md?plain=1#L3-L5
[bn01]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L7-L17
[bn02]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L19-L29
[bn03]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L31-L41
[bn04]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L43-L53
[bn05]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L55-L65
[bn06]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L67-L77
[bn07]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L79-L101
[bn08]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L103-L111
[bn09]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L113-L121
[bn10]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L123-L133
[bn-new]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L135-L142
[bn-map]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/BOTTLENECKS.md?plain=1#L144-L150
[ahe0]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/research/arithmetic-hodge-extension/00-semistable-integral-lattice-and-size.md?plain=1#L58-L66
[ahe1]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/research/arithmetic-hodge-extension/01-integral-weierstrass-lift-and-certified-size.md?plain=1#L7-L66
[a45]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/ad742051d4e3005e7faf8f459f7cb9d446658b93/mailbox/replies/A-039-CP-A45.md
[c39]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/3a87dff68e9fc4bae46e994df17c5521a24142a9/mailbox/replies/C-039-CP-C39.md
[ap192]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/3a87dff68e9fc4bae46e994df17c5521a24142a9/research/additive-period-geometry/125-sharp-exceptional-unit-order.md?plain=1#L5-L12
[e27]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/65ef8d73a418d0bf1ed0e43fdadbabb6d37d2030/mailbox/replies/E-037-CP-E27.md
[h06]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/mailbox/replies/H-004-CP-H06.md
[ahe3]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/research/arithmetic-hodge-extension/02-full-size-obstructions-and-frey-bridge.md?plain=1#L5-L29
[ahe5]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/research/arithmetic-hodge-extension/02-full-size-obstructions-and-frey-bridge.md?plain=1#L38-L71
[ahe14]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/research/arithmetic-hodge-extension/07-frey-shadow-grid-and-certified-density.md?plain=1#L5-L28
[ahe14x]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/research/arithmetic-hodge-extension/07-frey-shadow-grid-and-certified-density.md?plain=1#L30-L35
[ahe14m]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/research/arithmetic-hodge-extension/07-frey-shadow-grid-and-certified-density.md?plain=1#L64
[ahe14d]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/research/arithmetic-hodge-extension/07-frey-shadow-grid-and-certified-density.md?plain=1#L66-L78
[ahe15]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/research/arithmetic-hodge-extension/07-frey-shadow-grid-and-certified-density.md?plain=1#L80-L97
[ahe21]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/research/arithmetic-hodge-extension/11-extended-certified-grid-and-isogenies.md?plain=1#L5-L23
[ahe21p]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/research/arithmetic-hodge-extension/11-extended-certified-grid-and-isogenies.md?plain=1#L25-L32
[ahe30]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/research/arithmetic-hodge-extension/17-base-change-discriminant-and-counterexample.md?plain=1#L5-L54
[ahe31]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe71dd9a85feb4555cd7dfcdb8b4047f8706126f/research/arithmetic-hodge-extension/17-base-change-discriminant-and-counterexample.md?plain=1#L61-L72
[lu]: https://github.com/chrisjlui27/absolute-shtuka-lean/tree/d4c56c8c7ca16f3889adf93574dc9371fd18a322
[lu-r3]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/README.md?plain=1#L3
[lu-r7]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/README.md?plain=1#L7-L8
[lu-r9]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/README.md?plain=1#L9
[lu-r10]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/README.md?plain=1#L10-L12
[lu-r34]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/README.md?plain=1#L34-L41
[lu-r43]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/README.md?plain=1#L43-L47
[lu-qint]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/QSandbox/QInteger.lean#L26
[lu-qrad]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/QSandbox/QInteger.lean#L67
[lu-qcof]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/QSandbox/QInteger.lean#L91
[lu-delta]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/QSandbox/QInteger.lean#L129
[lu-qabc]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/QSandbox/QInteger.lean#L243-L259
[lu-two]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/QSandbox/QInteger.lean#L322
[lu-trunc]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/QSandbox/QInteger.lean#L361
[lu-nogo]: https://github.com/chrisjlui27/absolute-shtuka-lean/blob/d4c56c8c7ca16f3889adf93574dc9371fd18a322/QSandbox/NoGo.lean#L30-L31
[el]: https://github.com/elura172/absolute-shtukas/tree/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51
[el-r4]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/README.md?plain=1#L4-L5
[el-r37]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/README.md?plain=1#L37
[el-m1]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/docs/monograph_absolute_shtukas.md?plain=1#L1
[el-m29]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/docs/monograph_absolute_shtukas.md?plain=1#L26-L36
[el-m40]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/docs/monograph_absolute_shtukas.md?plain=1#L40-L51
[el-m57]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/docs/monograph_absolute_shtukas.md?plain=1#L57
[el-m80]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/docs/monograph_absolute_shtukas.md?plain=1#L78-L81
[el-m85]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/docs/monograph_absolute_shtukas.md?plain=1#L85
[el-m94]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/docs/monograph_absolute_shtukas.md?plain=1#L94
[el-m98]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/docs/monograph_absolute_shtukas.md?plain=1#L98
[el-m104]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/docs/monograph_absolute_shtukas.md?plain=1#L104
[el-m107]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/docs/monograph_absolute_shtukas.md?plain=1#L107
[el-z3]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/proofs_z3/verify_theorems.py
[el-t1]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/proofs_z3/verify_theorems.py#L55
[el-t2]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/proofs_z3/verify_theorems.py#L98
[el-t3]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/proofs_z3/verify_theorems.py#L150
[el-t4]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/proofs_z3/verify_theorems.py#L200
[el-t5]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/proofs_z3/verify_theorems.py#L261
[el-t6]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/proofs_z3/verify_theorems.py#L330
[el-t7]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/proofs_z3/verify_theorems.py#L387
[el-t8]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/proofs_z3/verify_theorems.py#L438
[el-t9]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/proofs_z3/verify_theorems.py#L472
[el-tr]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/src/moduli_admissibility.py#L78-L117
[el-fe]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/src/moduli_admissibility.py#L176-L227
[el-stub]: https://github.com/elura172/absolute-shtukas/blob/119f5db6a45cedb3b10fa32429a0b4dce2e9fd51/src/moduli_admissibility.py#L150-L174
