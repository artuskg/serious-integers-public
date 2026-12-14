# Brox and McCaffrey · 13 December 2026, 17:05 UTC

**Preserve the local results. No wall admission.** The requested tips add **21 commits on 26 paths**. Four more commits before the scheduled snapshot bring this to **25 commits on 31 paths**. S008 became [PR #33](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/pull/33). The fork adds no commits beyond upstream heads plus PR heads.

**First referee priority** is the new exact minimum for H09's two selected Hodge retractions below. It separates simultaneous rational inversion from the product of local optima. S11 also needs a factor $g$ in one deck transformation. Neither finding settles the original two marked maps. Gate C and D deltas are both **0/6 anchors, 0/41 files**. Tier-2 arguments receive zero credit.

## Stage 0 · Exact reconciliation

Against *watchlist v4* *(private archive)* at `2026-12-13T15:57:00Z`, initial local HEAD `1faeabd62fb42eca6320e4be5df4ccd2637c50ab`. Isolated bare Git objects only. Full non-shallow `git fetch` of both repositories' heads and PR heads into separate namespaces, no checkout or execution of upstream code. Read the registers first. For each Brox segment I used `git log --reverse --name-only old..new`, `git diff --name-only old new`, full patches and every parent diff. The union of parent paths equals each endpoint list. The disjoint ranges exhaust `git rev-list <all new tips> --not <all old tips>`. REST GET supplied PR metadata only.

**Snapshot.** Brox `git ls-remote` at 17:05:06Z matched the fetched 18 branches and 17 PR heads. Of 33 old pins, 28 stayed fixed, five advanced, none disappeared. Two names were new. Exclude synthetic `/merge` refs. The first advertisement at 17:03:23Z lacked #33. GitHub records its creation that second, and the fetch and 17:03:38Z advertisement both contained it. [#32](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/issues/32) is an issue. **#33 was the only PR above #31**, open, non-draft, same repository. [#9](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/pull/9) and [#19](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/pull/19) were open same-repository drafts. All three were unmerged. E had no matching PR. Re-pin on merge or rewrite.

All branches below omit `refs/heads/research/`. A PR number in the table means `refs/pull/<n>/head`. Count paired names once. S had no old pin. Its exact merge base is pinned main. The C and S intermediate commits are ancestors of the advertised tips. Only the snapshot documents the #33 alias.

| Ref and segment | Old SHA → new SHA | Commits / paths | Verbatim limit at that tip |
|---|---|---:|---|
| C · F0-5c-C-additive-period-geometry, #9 | `0145dc1ce106ac583f2cb8e4a5a3babeafd64039` → `8c5861742954ab83c005bf5d391286a66230b65f` | 2 / 4 | AP201 L86 “No independent degree, higher trace inverse or promotion.” |
| C+ · C and #9 publication | `8c5861742954ab83c005bf5d391286a66230b65f` → `5a48836b1c30a3d3b0001b1ffbb69abd35f29b59` | 1 / 4 | CP-C42 L96 “No external tensor theorem used as a foundation, no central promotion.” |
| E · F0-5c-E-relative-addition-geometry | `68fb1b2791dfb84db3963228457ea4ae011ff9a3` → `b451b7b81582e9791f10f3729f857fc4219301ca` | 7 / 5 | CP-E30 L43 “RAG-P1 not satisfied.” |
| H · F0-7a-H-arithmetic-hodge-extension, #19 | `4ec0a090953c76ad3f5e1b2ccc6c543ccd936b1c` → `b0d882f9983c6e85de3d6c385201dbcea724b37f` | 1 / 8 | CP-H09 L29 “Milestone 2 and AHE-P1 remain open.” |
| S · new support-S008-native-derived-audit | main `a8c4c53b60641be7427f438bde2c82a71be6ca76` → `4646d7e637df718f1481fee454d1c5e7029b0c25` | 11 / 9 | CP-S11 L49 “Neither E30 nor N1–N5 gives the original higher support, native Frobenius maps or the two original independent marked homotopies.” |
| S+ · S008 and new #33 at tip | `4646d7e637df718f1481fee454d1c5e7029b0c25` → `31e92007c186fffef129c61de10f6b0a98a05561` | 3 / 3 | S-008 reply L7 “No original higher cup or independent degree proof.” |

**Register precedence.** Main, S and S+ have identical [BOTTLENECKS.md](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a8c4c53b60641be7427f438bde2c82a71be6ca76/BOTTLENECKS.md#L5) and `manuscript/STATUS.md`. BN-03/04, BN-07 and BN-11 still require the original supports, independent size and degree control. L225 says “the unconditional and polylogarithmic/sharp quantitative targets remain open.” STATUS L277 reads “both marks, full support and actual finite-real metrics required”. C, E and H lack a root BOTTLENECKS and retain unchanged older STATUS ledgers (C L37 “independent global estimate missing”, E L49 “Gestalt relative realization exploratory/open”, H L170 “no gate promotion”). Their own closing paragraphs above govern the delta.

### Commit → file ledger

Paths are relative to [Brox](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering). Each line lists all touching commits in order. A plus after the segment key marks the later range. H26 and H27 denote the two numbered Hodge notes, AP200–202 the C notes 133–135 and RA208–210 the E note 93. Net C is 3 commits / 8 paths and S is 14 / 10 because S+ revisits two paths. Across the four branches there are 26 additions and five modified paths.

```text
A research/additive-period-geometry/133-native-equivariant-relative-monic-transfer.md  C 069c4fa5a20a, C 8c5861742954
A research/additive-period-geometry/134-native-graded-prism-and-invariant-overlap.md  C 069c4fa5a20a
A research/additive-period-geometry/135-native-phase-obstruction-coherent-evaluation.md  C 069c4fa5a20a
A research/additive-period-geometry/check_c42_native_packet.js  C 069c4fa5a20a
A checkpoints/F0-5c-C42-native-graded-transfer-and-phase-obstruction.md  C+ 5a48836b1c30
A mailbox/replies/C-042-CP-C42.md  C+ 5a48836b1c30
M research/additive-period-geometry/HANDOFF.md  C+ 5a48836b1c30
M research/additive-period-geometry/README.md  C+ 5a48836b1c30
A checkpoints/CP-E30-native-packet-and-inverse-graph-cost.md  E 5886da24c29d
A mailbox/replies/E-040-CP-E30.md  E 5ca661ede1ea
A research/relative-addition-geometry/93-native-monic-packet-graph-and-balanced-cost.md  E 7d7f1bea958d, E 5c705adf0564
M research/relative-addition-geometry/README.md  E b451b7b81582
A research/relative-addition-geometry/check_e30_native_packet.js  E 8eca121415f4, E 30f52e195f04
A checkpoints/CP-H09-native-hodge-and-joint-retraction-cost.md  H b0d882f9983c
A computations/CP-H09/check.py  H b0d882f9983c
A computations/CP-H09/output.txt  H b0d882f9983c
A mailbox/replies/H-007-CP-H09.md  H b0d882f9983c
A research/arithmetic-hodge-extension/26-native-hodge-root-chain-and-contractions.md  H b0d882f9983c
A research/arithmetic-hodge-extension/27-selected-hodge-flags-and-joint-cost.md  H b0d882f9983c
M research/arithmetic-hodge-extension/README.md  H b0d882f9983c
M research/arithmetic-hodge-extension/references.md  H b0d882f9983c
A checkpoints/CP-S11-native-monic-and-fixed-cut-audit.md  S 4646d7e637df, S+ 4254b8055e70
A computations/support/s11-equivariant-splitting-output.json  S 723b04c96bea
A computations/support/s11-equivariant-splitting.js  S 3241475a4bc2
A computations/support/s11-native-monic-output.json  S 83d29c8ea7c4
A computations/support/s11-native-monic.js  S 8447e01da5bf
A computations/support/s11-root-stack-and-balance-output.json  S c4418fd3be6a
A computations/support/s11-root-stack-and-balance.js  S 388f9654c32d
A research/all-degree-vojta/CP-S11-fixed-cut-approximation.md  S 400d8203b686
A research/intrinsic-comparison/native-monic-derived.md  S c19ba4c1d088, S f0a56d85bd3f, S 12d8efa7f17c, S+ 3a5db9019d80
A mailbox/replies/S-008-CP-S11.md  S+ 31e92007c186
```

**Coverage and citations.** A literal search of [ACTIVE_ERRATA](../wave-20/ACTIVE_ERRATA.md) and `history/` for every delta commit prefix and changed path found only a historical E README path, no matching new proof. The relevant controls are errata L55, 179, 196, 199 and [sweep 2](astra63_w21_intake_brox_sweep2_stage2_audit.md#L309). C41 AP197–199 supplies the monic orders, E29 RA206–207 the separate normalization and derived tests. E30 uses C41. H09 builds on H08 and S10.4 without replacing AHE39–40. C's second commit adds AP200 §5 in response to E30. CP-C42 cites E30, H09 and S11 only through `723b04c96bea`. S at `4646d7e637df` already reads E30. Only S+ adds N3c, explicitly reading AP200–202 at `8c5861742954` and the H09 handoff. S11-C separately depends on IR79a §2. The older §4 cutoff error at L139 survives unchanged. The concurrent frontier and errata update through `cca0d66228cb` adds no coverage of these commits.

**Provenance correction.** The watchlist's `BROX-CP086-S10` calls [#31](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/pull/31) merged. GET returned open and unmerged. `24b0f3fc83af` has 11 commits outside main. The S10 checkpoint, proof, script, output and reply are byte-identical on main via `2c4b69ee018e`. Content inclusion and PR state are separate facts.

### Fork reachability

All ten [McCaffrey](https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering) heads match the *earlier inventory* *(private archive)* exactly, including the two watchlist pins. Each old→new log and diff is empty. `git rev-list --left-right --count fork...parent` gives **fork-only / parent-only** below. Same name unless indicated.

| Fork head | SHA prefix | Against Brox |
|---|---|---|
| main | `a47d824ef1a4` | 0 / 35 |
| F0-5c-C-additive-period-geometry | `d340a8eb83fe` | 0 / 57 at C+, 0 / 56 at C |
| F0-5c-E-relative-addition-geometry | `6367d0c07caa` | 0 / 25 |
| F0-5c-kummer-frobenius | `8c54eacc765d` | 0 / 36 |
| F0-5c-F-unified-logarithmic-shtukas, F0-5c-capacitary-leaves, F0-5c-positivity-strategies, docs/conditional-lean-target-roadmap | `20a5fcbc9129`, `3c21ca74de23`, `88400d0e95c3`, `332c5a02ea1e` | 0 / 0 each |
| F0-5c-milnor-wood-template, A2-sum-product-reduction | `c06a6fd3198c`, `7f15a48ac637` | 0 / 0 vs closed, unmerged third-party #16 and #15 respectively |

Subtracting **all Brox branches alone** leaves just #16 within the requested subset, plus #15 across the full fork. Subtracting **branches and PR heads** leaves nothing. *RV-18/19* *(private archive)* already separate ThreeSets ⇒ ManyTerms from the missing arithmetic Milnor–Wood bound. No new Row 19 input.

## Stage 1 · Decisions after testing each scope

**ADMITTED** below preserves a correction, obstruction or intermediate lemma for targeted review only. No recurring compute, script replay, wildcard budget, publication or promotion follows. Referees are recommendations. No second lineage has signed this report.

| Scope and test against the stated limit | Gate → disposition | Mathematical wake_condition or action | Referee |
|---|---|---|---|
| AP201–202, RA209–210, S11 N2–N5. Do equal invariants, trace-free End or one-ring Hom descent erase the return cost? AP201 L82, AP202 L39–49, RA210 L109–124 and N4–5 L261–280 give explicit failures. | S0-C → ADMITTED | Retain the local counterexamples, including the difference between the two graph coordinates and the original marks. | Carbon on the algebra and phase if reused |
| S11 N1 L40 under its own $M$-level change of splitting | S0-C → REFUTED | Replace the exponent as in §4. Keep N3c's full deck action. | Carbon with the previous item |
| AP200, RA208 and S11 N3a–c. Does changing the lift give both required paths? CP-C42 L91–96, CP-E30 L43–50 and S+ N5 L280 explicitly lack them. | S0-X → DEFERRED · P | Construct a nonzero weight-four trace on one supported object with both original ideal and Frobenius maps, both cup homotopies, full Tor or justified truncation, and a paid finite-real degree comparison. | Carbon on P waking |
| AHE41–44. Does cheap kernel saturation permit cheap independent inversion? H27 L56–92 separates their costs. | S0-C → ADMITTED | Review §1's sharper minimum on the selected pair. Preserve the order-two pure tensor formulas separately. | **Carbon now** on the metric and lattice argument |
| Do the selected rows bound the minimum on critical families? H26 L74–78 and H27 L122 leave this open. | S0-X → DEFERRED · H | Prove $s(U_E)\ge-\delta h_F(E)-C$ uniformly for some fixed $\delta<2$ on the critical fixed or inexpensive-field deficit family, including dyadic and different costs. | No further review now |
| S11-C C1–C4. One maximal minor controls one cut. Does the sum of two cut prices work? L89–95 gives an unbounded defect. | S0-C → ADMITTED | Preserve C1–2 and the two-wire counterexample. Keep C3–4 tied to the literal A1 hypotheses. | Fable for C3–4 before reliance |
| S11-C transfer to Wall 1, Row 39. Does the same error array have both rank saving and selector surplus? See paired text below. | S0-W screen → DEFERRED · V | On the actual decoder with $A,T_0$ together and $M$ opposite, prove a rank saving $e^{-cX}$ relative to ideal rank for fixed $c>0$ after all tags, uniform in packet dimension $b$, or certify the planar sum comparison. | Fable on V waking |
| Fork aliases, index and mailbox duplication, scripts and output as independent proofs, B6 constant change alone | S0-C → DROPPED as separate leads | Keep custody of sources. The split evaluation still costs order $(a+\delta)\sqrt q$ per rank. Correct #31 metadata. | None |

**Paired Row 39 test.** [VojtaConjecture.lean L355–359](../../statements_only/statements_only/VojtaConjecture.lean#L355-L359), byte-equal to the immutable tar, requires

```lean
  ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
    ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
      K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
      Inequality lK lD lA S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F))
```

[CP-S11-C L3](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/4646d7e637df718f1481fee454d1c5e7029b0c25/research/all-degree-vojta/CP-S11-fixed-cut-approximation.md#L3) gives its own boundary. “The final rectangle and simultaneous position argument still require a compatible comparison theorem; this is not a proof of A1, a replacement of IR79's finite axiom package, or an unrestricted field-cost estimate.” A matrix cut is a flattening. The exceptional $Z$ and exponent $B$ in Lean must work before $F$ varies. Even resolving the flattening problem would still leave this quantifier and rate gap.

**Other wall tests.** [Frontier](../wave-20/FIVE_BIN_FRONTIER.md) W1-001, B2-004 and B3-001/002 still lack a priced relation on $X,Y,Z,X+Y+Z$ under both `hle` and strict `hlt`, the $4^r(r+1)^2(1+H)$ normal or the Row 02 third tower at $12n+90$. The $5$-adic phase supplies no signed analytic upper bound for the $A_5$ virtual difference, faithful spin or cyclic mixed differences, or unconditional ERH (W2-001/003, B4-017). A selected Hodge splitting supplies no ground-field QM orbit minimum, cubic $D^{1/4}$ bound, global additive count, all-strata Higgs argument or uniform surface count (W3-001/003, O-001, B2-025/029). B5-001 screened out no substantive delta. No item merely raises a FourTerm degree, fixed Skolem order, small solvable group order or $D_5$ moment floor. No Lean file changed and no new note explicitly maps the 41 files.

## 1. LOAD-BEARING PROVED

**Scope.** Paper arguments are `exec: false`. Intake evidence is one lineage. The new optimization is proved here on explicit data and tagged `unchecked` for distinct-lineage review. Do not build on it before that review.

**Git census · EXACT-COMPUTED** `[theorem | independent_audit | instance]` · `exec: true`. For exactly the advertised names and old tips above the commit set differences are those in Stage 0. Equality of two names was tested by object ID, ancestry by reachability. #16 is the boundary case where dropping PR refs changes the answer. The ledger binds the computation to its inputs.

**One-cut inequalities · PROVED-FULL** `[implication | independent_audit | class]` · `exec: false`. [S11-C L5–59](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/4646d7e637df718f1481fee454d1c5e7029b0c25/research/all-degree-vojta/CP-S11-fixed-cut-approximation.md#L5-L59). For any number field take weights $n_v=[K_v:\mathbb Q_{v_0}]/[K:\mathbb Q]$, where $v$ lies above $v_0$. Set $\log^+0=0$. With finite entry maximum and archimedean Frobenius norm $F_v$, fix a flattening of nonzero $Y$ of rank $s$ and **one** nonzero $s$-minor.

* C1. At selected finite places let $Y$ be integral and approximable within $e^{-a_v}$, $a_v>0$, by matrices of rank at most $R\le s$. Put $A=\sum_{\rm selected}n_va_v>0$, $\Lambda=\sum_v n_v\log^+ F_v(Y)$. Every nonzero term of the row expansion needs at least $s-R$ error rows. Integrality, Hadamard elsewhere and the product formula give $(s-R)A\le s\Lambda$, hence $s/R\le(1-\Lambda/A)^{-1}$ when $\Lambda<A$. At 3 take rows $(1,1),(1,-2)$, duplicate the first column to approximate, and get $s=2,R=1,\sqrt7<3$. At equality $Y=(3)$ allows the zero approximation.
* C2. Let $Y=E_v+Z_v$ at each place, $E_v\ne0$ from a finite collection, $\operatorname{rk}Z_v\le R$, $\sum n_v\log F_v(E_v)\le-\sigma h$ and each positive log sum at most $Ch$, with $\sigma>0$, $C\ge0$, $h>2\log2/\sigma$. At most $R$ rows come from $Z_v$. For $R<s$ use $s-R$ factors of $F_v(E_v)$ and $R$ local maxima of $1,F_v(E_v),F_v(Z_v)$. Only infinity costs $2^s$. Thus $s(\sigma h-\log2)\le R(2C+\sigma)h$, also immediate for $R\ge s$. For $Y=\operatorname{diag}(11,1)$ keep only the first diagonal entry in $E_{11}$ and only the second elsewhere. This realizes $s=2,R=1,\sigma=C=1,h=\log11$ with one fixed minor. A single global $E$ cannot give the strict negative sum by the product formula.

**Selected Hodge rows · PROVED-FULL on the stated model, awaiting independent audit** `[implication | unchecked | class]` · `exec: false`. The source [AHE41 (41.1)](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/b0d882f9983c6e85de3d6c385201dbcea724b37f/research/arithmetic-hodge-extension/26-native-hodge-root-chain-and-contractions.md#L27-L34) and [AHE43–44 (43.1), (44.1)–(44.3)](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/b0d882f9983c6e85de3d6c385201dbcea724b37f/research/arithmetic-hodge-extension/27-selected-hodge-flags-and-joint-cost.md#L54-L92) give the data and the order $2h+O(1)$. The strict uniqueness and exact minimum below are this intake's deduction.

For any number field $K$ of degree $d$, let $W,B$ be metrized lines of normalized degrees $h,-h-\log\pi$, $I$ the reduced conductor ideal with $\bar n=\log\mathrm N(I)/d\le2h$, and $f=s_0$ an integral splitting in the stated model. Use the degree-zero source lattice with summands $G_i=I^{\lceil i/2\rceil}W^if(B)^{4-i}$, $0\le i\le4$, and target $T^{\oplus2}$, $T=I^2W^4$. Take $a:B\to IW$ nonzero. The rows of $A$ are fourth powers of the retractions onto $W$ killing $f\pm a$. At each embedding write $f(b_0)=V_0+yW_0$, $a(b_0)=xW_0$ in orthogonal unit frames with $b_0$ unit. Use the symmetric quotient norm, ordinary lattice norms at finite places and $C(J)=\sum_v n_v\log^+\|J\|_v$ for $K$-linear right inverses. Define

$$
D_\sigma=\begin{pmatrix}2x&2y\\0&1\end{pmatrix},\qquad
G=\left(\prod_{\sigma:K\hookrightarrow\mathbb C}\max\{2\sqrt2|x|,\|D_\sigma\|_2\}\right)^{1/d}.
$$

If $G<(\pi/\sqrt3)e^{2h-\bar n}$, the half-sum and half-difference inverse $J_0$ is the **unique minimizer**, with

$$
\exp\min_{AJ=1} C(J)=(\pi/\sqrt2)e^{2h}G.
$$

* **Attainment.** Send $(c_+,c_-)$ to their half-sum in $W^4$ plus $f a^{-1}$ applied to one factor of $(c_--c_+)/2$ in $W^3B$. The last two columns in local lattice frames are $(-t_v,t_v)$ and $(1,1)$ where $a(b)=t_v w$. The finite cost is $d_a+\log2$, $d_a=d^{-1}\sum_{v<\infty}v(t_v)\log\mathrm Nv$. In orthonormal sum/difference input coordinates and output basis $W_0^4,2W_0^3V_0$, the matrix is $D_\sigma/(2\sqrt2 x)$. Since $d^{-1}\sum_\sigma\log|x|=d_a-2h-\log\pi$, taking positive parts gives exactly the displayed price.
* **Exclusion.** Any other inverse must use some $i\le2$ since the last two columns are generically independent. Choose the least such $i$ and one target summand on which that coefficient is nonzero, fixed across all places. The first nonzero coefficient is a $K$-rational line map $T\to G_i$. Its norm is at most $\|J\|_v$ at each finite place. At infinity, the orthogonal monomial $W_0^i V_0^{4-i}$ cannot receive a contribution from any higher index. Its norm is $\binom4i^{-1/2}$. The product formula for that one coefficient, with the product metric from $W,B$ on $G_i$, gives

$$
e^{C(J)}\ge\frac{\exp((4-i)(2h+\log\pi)-(2-\lceil i/2\rceil)\bar n)}{\sqrt{\binom4i}}
\ge\frac{\pi^2 e^{4h-\bar n}}{\sqrt6}.
$$

Of the three lower bounds, the one for $i=2$ is smallest because $0\le\bar n\le2h$. The last bound strictly exceeds the cost factor of $J_0$ under the stated hypothesis. No choice of denominators or embedding-dependent leading coordinate escapes this bound.

**Rational consequence.** For the adjacent rational choice $a(b)=Nw$ with $N=\mathrm N(I)$, $x=N e^{-2h}/\pi\le1/\pi$ and $|y|\le x/2$, one has $1\le G=\|D\|_2\le\sqrt{1+5x^2}<\pi/\sqrt3$. Thus uniqueness holds even at $x=1/\pi$, and $e^{\min C-2h}\to\pi/\sqrt2$ along any such sequence with $x\to0$. This asserts no such infinite family. For a nonempty algebraic model take $K=\mathbb Q,N=2,e^{2h}=8/\pi,y=0$, so $x=1/4$ and $G=1$. At $a=0$ both rows coincide. Equality in the general sufficient comparison alone gives no strict exclusion.

**Numerical separation on the supplied intervals · PROVED-FULL as an implication** `[implication | independent_audit | instance]` · `exec: false`. For H27 L110–118 take $N=53130$, $10^{12}x\in[69034591018,69034591019]$, $10^{12}|y|\in[4606597446,4606597447]$. Put $p(t)=t^2-(1+4x^2+4y^2)t+4x^2$. The larger root is $G^2$. For $L=544222.94887,U=544222.94890$ the two rational substitutions $t_L=2(x_{\max}L/N)^2$, $t_U=2(x_{\min}U/N)^2$ exceed one. Even at the upper bound for $p(t_L)$ and lower bound for $p(t_U)$ from interval arithmetic, $p(t_L)<-3\cdot10^{-11}$ and $p(t_U)>4.8\cdot10^{-11}$. Hence $L<e^{\min C}<U$. The upstream product of separate local optima is in $[544182.637398,544182.637399]$. The strict gap agrees with the upstream qualification. These conclusions take the H09 input enclosures as given.

## 2. CONDITIONAL-SKETCH

* **P · supported comparison** `[implication | unchecked | class]`. For $M=5^n,L=5^N,g=M/L$, $1\le N\le n$, $v=d_i\ell$, fix $r^M=5$, $V^M=a$ a unit, $Z=r^vV$, $Y=V^g$, $W^M=1-Z$. AP200 L43–65 transfers both terms of $A_1K_1-A_0K_0$ with the ratio root fixed. The triple cross terms cancel by distributivity. RA208 uses moving splitting roots. AP200 §5 and S+ N3c reconcile the lifts only with the deck group retained. S11 N3 gives residual orders $M,g\gcd(L,v),\gcd(M,v)$ on raw, intermediate and normalized charts. The one-ring scalar comparison and N5 stable subdiagram assume actual maps. First missing step is to identify both source-ideal maps on a trace-specific support and compute their simultaneous fiber. The scalar prism and finite-gauge inputs of AP201–202, including the multiplicative Bockstein, have no independent higher comparison here.
* **H · application** `[implication | unchecked | class]`. AHE42 obtains $S\le2S_4+\sqrt3S_3$ by subtracting integral contractions with quotient factors 4 and 3. Pure powers give a reverse bound on bounded data. AHE43 uses equal-parity columns with equal native grades, hence a width-zero common kernel line. Even §1 only prices inversion. Promotion needs a genuinely independent estimate for $S$, or identification with the original marked outputs and their actual metrics. The H09 script, output and H04 dependency match the stated SHA-256s. The AGM enclosures were not independently replayed.
* **V · global transfer** `[implication | unchecked | class]`. [IR79a L41–70](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a8c4c53b60641be7427f438bde2c82a71be6ca76/research/independent/81a-transfer-models.md#L41-L70) requires simultaneous approximation of the appended differences. With total prime weight $\ge e^{900X}$, precision $he^{-410X}/2$ and positive budget $5h$, C1 gives $\Lambda/A\le10e^{-490X}$. C2 needs the same insertion tag and placewise probe choice for the whole word. Verify this decoder interface before using C4. The horizontal cut separates $A,T_0$, so the test wire spends the same $\log m$ as the selector. The vertical cut gives $\log m$ surplus without the required rank saving. V is the remaining matrix test.

## 3. HUNCHES & HALF-PROOFS

None. P, H and V are explicit missing inputs.

## 4. REFUTED-NEGATIVE

**New, localized erratum** `[counterexample | refuted | instance]` · `exec: false`. [S11 N1 L35–40](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/31e92007c186fffef129c61de10f6b0a98a05561/research/intrinsic-comparison/native-monic-derived.md#L35-L40), introduced at `12d8efa7f17c` and unchanged at both S tips, says “Changing T_i by T_i tau_i changes it by tau_i^(-2l), and the independent changes of splitting are retained.” But $T_i^M=u_i^2$, $T_L=T_i^g$, $\eta_L=Y^4/T_L^{2\ell}$. Holding $Y$ fixed, $T_i\mapsto T_i\tau_i$ multiplies $\eta_L$ by **$\tau_i^{-2g\ell}$**. At $(M,L,\ell)=(25,5,1)$ the universal coordinate of $\mu_{25}$ has order 25 even in the characteristic-five group algebra by its monomial basis. The printed multiplier has order 25, the correct one has order 5. They agree for $g=1$ and the printed exponent works if $\tau_i$ denotes the *lower* root change. [AP200 L78–80](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/8c5861742954ab83c005bf5d391286a66230b65f/research/additive-period-geometry/133-native-equivariant-relative-monic-transfer.md#L78-L80), RA208 and S+ N3c L222 use the correct reduction. The splitting script tests the moving grade and never varies this independent deck multiplier.

**Scoped barriers** `[counterexample | independent_audit | class]` · `exec: false`.

* AP201 §4 and S11 N4. At $M=25,L=5,v=1$ all invariant inclusion exponents $\lfloor vj/M\rfloor$ vanish for $0\le j<M$. Yet the periodic differentials $Z(1-S), Z^{g-1}\sum S^j$ give odd Tor $D/Z^{g-1}D$ and positive even Tor $(D/ZD)^{g-1}$ for $D$ the normalized order. The shift difference has augmentation-zero image and constant kernel. Summing the invariant carries $\lfloor(([vj]_M+vk)/M)\rfloor$ gives $vk$ by permutation. Every positive degree therefore has length 4, or 100 with $W$. At $g=1$ it vanishes. Taking invariants first loses the overlap.
* AP202 L18–41. On the stated two grades $\partial_*+5\partial_0+2\partial_1$ becomes $\partial_U$ for $U=X_*,A=X_0-5U,B=X_1-2U$. Exponents 1 through 4 are units modulo $L$, so the degree-four kernel has rank 5 and image rank 10. Comparing diagonal monomials forces any additive primitive function on the cyclic diagonalizable group to vanish. This explains the loss of the order-$L$ phase in that coherent evaluation, with no such conclusion for enriched gauges.
* RA209–210 L70–115. For $\ell=2M-1$, $d_i=1,5,2$, the relative raw column $(5^{v+n-2d_i}X,0,5^v)$ vanishes modulo $L$ while the $W$ equation maps identically. The full lower phase multiplication subspace still pays $v/2$ per trace-free rank after averaging the splitting basis, since $\sum_{i=1}^{L-1}vi/L=v(L-1)/2$. The scalar trace can project to the constant coordinate for free. Whether such a projection preserves the two higher marks remains open. Use the coefficient-base End corrected in `5c705adf0564`.
* S11-C L93. Two disjoint rectangular blocks with cut ranks $(R,1)$ and $(1,R)$ give $(R+1,R+1)$ on direct sum. For fixed positive weights $a,b$, the weighted log-price exceeds the larger individual price by at least $\min(a,b)\log R$. This defeats a uniform constant overhead, leaving a restricted same-array bound open.

**Proposed errata row** for the coordinator. Tracked registers remain untouched under the intake instruction.

| Source | Claim | Verdict | Correction | Evidence |
|---|---|---|---|---|
| Brox S11 `4646d7e637df` → `31e92007c186` | N1 L40 deck change at level M | REFUTED as printed | Use `tau_i^(-2g l)` upstairs. At (25,5,1) order 5 replaces 25. N3c retains the factor. | This report §4, AP200 §5 |

## 5. DO-NOT-REDO

* If only degree-zero agreement or a scalar Hom bound is supplied, stop before inferring tensor descent. Require the actual periodic overlap and both marked paths.
* If a proposed inverse ignores the joint image or replaces the metric, charge the determinant change. If it concerns other rows, do not transfer the selected-pair obstruction.
* If only the two separate flattening ranks improve, stop before the selector conclusion. If a fork matches a PR object, count it once.

## Watchlist proposal · JSON Patch

Apply only to the named 15:57 baseline. The patch advances the seven affected Brox names to the **17:05** tips, records all ten unchanged fork heads, corrects #31's status and appends P, H and V. It leaves unrelated pins and the global sweep time to the coordinator.

```json
[
  {"op": "test", "path": "/updated_utc", "value": "2026-12-13T15:57:00Z"},
  {"op": "test", "path": "/tier_1_high_priority/1/repo", "value": "JoseBrox/Absolute-shtukas-reverse-engineering"},
  {"op": "replace", "path": "/tier_1_high_priority/1/pinned_refs/refs~1heads~1research~1F0-5c-C-additive-period-geometry", "value": "5a48836b1c30a3d3b0001b1ffbb69abd35f29b59"},
  {"op": "replace", "path": "/tier_1_high_priority/1/pinned_refs/refs~1heads~1research~1F0-5c-E-relative-addition-geometry", "value": "b451b7b81582e9791f10f3729f857fc4219301ca"},
  {"op": "replace", "path": "/tier_1_high_priority/1/pinned_refs/refs~1heads~1research~1F0-7a-H-arithmetic-hodge-extension", "value": "b0d882f9983c6e85de3d6c385201dbcea724b37f"},
  {"op": "add", "path": "/tier_1_high_priority/1/pinned_refs/refs~1heads~1research~1support-S008-native-derived-audit", "value": "31e92007c186fffef129c61de10f6b0a98a05561"},
  {"op": "replace", "path": "/tier_1_high_priority/1/pinned_refs/refs~1pull~119~1head", "value": "b0d882f9983c6e85de3d6c385201dbcea724b37f"},
  {"op": "add", "path": "/tier_1_high_priority/1/pinned_refs/refs~1pull~133~1head", "value": "31e92007c186fffef129c61de10f6b0a98a05561"},
  {"op": "replace", "path": "/tier_1_high_priority/1/pinned_refs/refs~1pull~19~1head", "value": "5a48836b1c30a3d3b0001b1ffbb69abd35f29b59"},
  {"op": "test", "path": "/brox_forks_watch/1/repo", "value": "mccaffrey-jonathan/Absolute-shtukas-reverse-engineering"},
  {
    "op": "replace",
    "path": "/brox_forks_watch/1/pinned_refs",
    "value": {
      "refs/heads/docs/conditional-lean-target-roadmap": "332c5a02ea1e1040e5e1b8bd0c2bb0e319962d57",
      "refs/heads/main": "a47d824ef1a4e8d2af190a06e53072976087d682",
      "refs/heads/research/A2-sum-product-reduction": "7f15a48ac6372f351d2fc8112b939946e5f1e98f",
      "refs/heads/research/F0-5c-C-additive-period-geometry": "d340a8eb83fe68ee64e425bede4d2173e919942d",
      "refs/heads/research/F0-5c-E-relative-addition-geometry": "6367d0c07caa7c41949898964a4c6617deb5aca8",
      "refs/heads/research/F0-5c-F-unified-logarithmic-shtukas": "20a5fcbc9129d543831461940afce7990f11a1ed",
      "refs/heads/research/F0-5c-capacitary-leaves": "3c21ca74de239ac28a04db8a4fe868e2d6fb7e3c",
      "refs/heads/research/F0-5c-kummer-frobenius": "8c54eacc765d165a630ab9e9120aa53bb85bcec2",
      "refs/heads/research/F0-5c-milnor-wood-template": "c06a6fd3198c96478decf0125c7729a87947c9e2",
      "refs/heads/research/F0-5c-positivity-strategies": "88400d0e95c3800d97d83afad546e4b0289fa3ad"
    }
  },
  {"op": "test", "path": "/intake_funnel_v4/deferred_bridges/14/id", "value": "BROX-CP086-S10"},
  {"op": "replace", "path": "/intake_funnel_v4/deferred_bridges/14/ref", "value": "JoseBrox main a8c4c53b60641be7427f438bde2c82a71be6ca76 (CP-086, S10 files incorporated at 2c4b69ee018e). PR #31 24b0f3fc83af6688506e3df806f66c3c6e222465 open and unmerged at 17:05Z."},
  {
    "op": "add",
    "path": "/intake_funnel_v4/deferred_bridges/-",
    "value": {
      "id": "BROX-C42-E30-S11-MARKS",
      "ref": "JoseBrox #9 5a48836b1c30a3d3b0001b1ffbb69abd35f29b59, E30 b451b7b81582e9791f10f3729f857fc4219301ca, #33 31e92007c186fffef129c61de10f6b0a98a05561",
      "summary": "AP200-202, RA208-210 and S11-N preserve the ordinary packet, periodic Tor and phase costs. S11 N1 L40 needs tau_i^(-2g l) for the M-level deck action.",
      "wake_condition": "Realize a nonzero supported weight-four trace with both original ideal and Frobenius maps and cup homotopies on one fiber, full Tor or justified truncation, and a finite-real degree bound."
    }
  },
  {
    "op": "add",
    "path": "/intake_funnel_v4/deferred_bridges/-",
    "value": {
      "id": "BROX-H09-JOINT",
      "ref": "JoseBrox #19 b0d882f9983c6e85de3d6c385201dbcea724b37f (AHE41-44)",
      "summary": "Pure contractions compare minima. Cheap interval kernels coexist with joint inverse cost 2h+O(1) for selected neighboring retractions. No uniform lower-size exponent.",
      "wake_condition": "Prove s(U_E) >= -delta h_F(E)-C for one fixed delta < 2 uniformly on the critical fixed or inexpensive-field deficit family, retaining dyadic and different costs."
    }
  },
  {
    "op": "add",
    "path": "/intake_funnel_v4/deferred_bridges/-",
    "value": {
      "id": "BROX-S11-SELECTOR",
      "ref": "JoseBrox #33 31e92007c186fffef129c61de10f6b0a98a05561 (CP-S11-C, IR79a section 2)",
      "summary": "A single maximal minor controls simulation and insertion per cut. Horizontal rank saving and vertical selector surplus remain separate.",
      "wake_condition": "On the actual decoder with A,T0 together and M opposite, prove an exp(-cX) rank saving relative to ideal rank after all tags, c>0 uniform in b, or certify the planar sum comparison."
    }
  }
]
```

## Completion record v2

The report digest follows the prior sweep convention. Hash the UTF-8 report with just the 64 digest characters below set to ASCII zeros. The handback gives the raw file hash. This single-report intake has no verifier or inbox deliverable.

```yaml
completion_record:
  proved: "For the 17:05 heads, the complete delta is 25 commits on 31 paths [theorem | independent_audit | instance]. C1–2 hold for each fixed cut under §1 [implication | independent_audit | class]. For every §1 Hodge pair over a number field with nbar <= 2h and G < pi exp(2h-nbar)/sqrt(3), J0 uniquely minimizes cost at exp(cost) = pi exp(2h) G / sqrt(2) [implication | unchecked | class]."
  open_assumptions: "Actual supported Frobenius maps and marked homotopies, independent uniform Hodge size, selector-cut rank gain, field-uniform cut and price. H09 numerical application takes the input enclosures as given."
  hunches: "none"
  refuted: "S11 N1 L40 literal upper deck multiplier at M=25, L=5, l=1 [counterexample | refuted | instance]. The lower-coordinate formula survives. See the proposed errata row in §4."
  do_not_redo: "If only coarse equality, cheap interval kernels or separate cut ranks are supplied, stop before descent, cheap inversion or a planar sum rule respectively."
  gate_c_delta: "0/6 anchors, 0/41 files. Gate D also unchanged."
  research_leverage: "MEDIUM — Exact selected-pair inverse and a deck correction isolate two concrete comparison costs without a wall closure."
  audit_needed: "Carbon for §1 Hodge leading coefficient, finite lattices and real norm, plus §4 deck scope. Fable for S11-C C3–4 if used. No referee dispatched."
  next_attack: "Test the leading-coefficient exclusion on the actual two marked outputs once a common supported comparison identifies their filtered source and metrics."
  deliverables_sha256:
    report: "attacks/wave-21/astra63_w21_intake_1705z_brox.md 9ea12f16d3f898bfa80d955acc954f81f453e51e51987be49fe07c6befbff38a"
    verifier: "none"
    inbox: "none"
```
