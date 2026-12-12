# Cross-family audit of W19-6P1 against the blind benchmark `a2dfcc8`: universal analytic tensor-power stabilization

Fable 5.2 audited the Web 6 Pro response W19-6P1 claim by claim and compared it with Astra's blind benchmark, committed at `a2dfcc89a28b4a4a5d76bbb9d3852a3fdb83e7d6` and pinned at checkout `e55b0a54eeb2f2f7ca3e75fb9bc2c5f10465a350`. Each claim was proved again by hand, recomputed, or traced to its source. The recomputation uses a new exact verifier that shares no code with the benchmark's: other group models, character tables by lattice reduction of monomial characters, its own rational simplex with re-checked certificates, and an inradius certificate for the infinite tails. No Lean, lake or leanchecker command was run.

| Document | Scope | Claims | VERIFIED | QUALIFIED | REFUTED |
|---|---|---:|---:|---:|---:|
| W19-6P1 (36,978 B) | K01–K75: every mathematical, archive and custody claim | 75 | 67 | 8 | 0 |

- **No refutation.** The 8 QUALIFIED claims are five statements about the response's certificate package, which is not in custody (K06, K38, K57, K73, K75), its tail-start numbers (K34), one geometric table entry that rests on a stipulation (K59) and the stipulated product identity (K69).
- **No numerical disagreement between the two documents.** They share 210 threshold numbers, five pole cutoffs, the real-interval lists of five groups, the four local thresholds and the comparison 1 against 6 for Q8. All were recomputed and agree three ways.
- **(a) Original-group failure: caught by both.** W19-6P1 passes to the faithful image G/ker V, inflates, and gives the sign of S5 and 1 ⊕ sgn as counterexamples. The benchmark does the same and adds a nonlinear example and an exact criterion.
- **(b) Two cones: separated by both.** In the literal projected cone the A5 thresholds are 4,4,1,1, because χ_4 = Ind from A4 of 1, minus 1. In the entire-Hecke cone they are 4,4,2,1.
- **(c) Thresholds: 63 of 63 cells reproduced.** All 322 numbers of the benchmark agree with the recomputation. W19-6P1 states 30 cells in full and the doublet entries of 24 more; every stated entry agrees. The nine pole cutoffs 2, 2, 1, 2, 4, ∞, 1, ∞, ∞ agree as well.
- **(d) Bounds: both correct, neither sharp.** The benchmark's (N² − 1)γ^d ≤ 1 and W19-6P1's three bounds were derived again and tested on 30 rows.
- **Only in W19-6P1:** a universal theorem that pure tensor powers never fill a proper cone. Its proof is correct, and it settles a question that the benchmark lists as open.
- **Only in the benchmark:** the original-group criterion, the raw cone, full rows for the four local groups, and exact generator counts for symmetric powers and tensor words. All reproduced.
- **Gate C:** neither document inflates an anchor. The Artin and Dedekind entries are unconditional theorems about tensor families; d = 1 stays open in both.

*Response* *(private archive)* · [Benchmark](astra_w19_universal_analytic_tensor_stabilization.md) · [Independent verifier](../checks/fable_audit_w19_6p1_check.py) · [Prompt](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md) · [Six anchors](../../STRENGTH_LEDGER.md#L13-L23)

## 0. Custody, rules and HEAD drift

| Path | Bytes | SHA-256 | Role |
|---|---:|---|---|
| `attacks/wave-19/private-response-archive/prompt_w19_6p1_response.md` | 36,978 | `401af9223643bd1a275b5a468c47c007973b65f318e035c8a83db46f550f2d78` | audit target, pinned |
| `attacks/wave-19/astra_w19_universal_analytic_tensor_stabilization.md` | 43,262 | `bb2c2654378283168b464e45d3499aa1086064260d34b403bdc3a95f079cd5ae` | blind benchmark, pinned |
| `attacks/checks/astra_w19_universal_analytic_tensor_stabilization_check.py` | 33,191 | `c1b322b0280a5171c142c41fe463367d0da407706479dce8036bfb2041a18980` | benchmark verifier, pinned (replayed read-only) |
| `attacks/wave-15r/statements_only.tar` | 346,624 | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` | statements archive, pinned (41 regular members) |
| `attacks/wave-19/web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md` | 12,031 | `d96d43c138c8f2234090c3154d27f37ce2995773686f07ab5998640e6ea39ad0` | prompt of W19-6P1, read |
| `attacks/wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md` | 74,622 | `1af4abe6e297682b76ed210817d712590f08284708a218ef252c676446eeaf96` | geometric record, read |
| `attacks/wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md` | 45,557 | `923de0fecc3f4a06f301050bf77ad22661ebca79085122005c9e00aa0b1bfb69` | geometric record, read |
| `STRENGTH_LEDGER.md` | 21,281 | `36420b3d24bcfd028ea50267e024f90ef37bdf5857520259879ae7983a60eb3b` | six canonical anchors, read at audit-time HEAD |

[computed] The four pinned inputs have the sizes and digests of the brief; the verifier hashes them again on every run. The response and the archive TAR are not tracked by git, so their custody rests on these digests. The five cited Lean files under `statements_only/statements_only/` are byte-identical to the TAR members, so the links below may point to them. The benchmark's own verifier was replayed with `--selftest`; it reads the archive, writes nothing and exits 0 with its PASS line. [Custody stage](../checks/fable_audit_w19_6p1_check.py#L2042-L2084)

[read] The certificate package of W19-6P1 is not in the repository. The response gives its SHA-256 as `dd06ef0d…0022` (*L26–L29* *(private archive)*). Nothing below uses it.

**Rules kept.** No Lean, lake or leanchecker command. No commit, push or deletion. No tracked file was edited: the files written in the repository are this report, the verifier and one wiki inbox entry. No shell `rm`. Python ran only through `uv run --offline --with sympy python3 -B`. Scratch work stayed outside the repository.

**HEAD drift.** The pin is `e55b0a5` (2026-12-12 05:37 +07:00). When this report was generated HEAD was `afb9997`, 8 commits later. None of these commits changes the benchmark, its verifier, the prompt or the two Wave 17 records. `STRENGTH_LEDGER.md` changed only from line 29 on; its anchor table in lines 13–23 is the same at both commits. One of the commits is Wiki Pass v21, which curated the benchmark into blocks B424 and B425. The verdicts here refer to the pinned bytes.

## 1. Head-to-head: W19-6P1 against `a2dfcc8`

**Notation.** F is a family of subgroups: all, abelian (ab) or cyclic (cyc). M_F is the projected cone of the prompt, generated by Ind_H θ minus its trivial part for every linear θ ([prompt L24](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md#L24)). The response writes C_F and the benchmark B_F for the entire-Hecke cone, generated by Ind_H θ with θ ≠ 1 only. U_F is the benchmark's raw cone with the trivial coordinate kept. Irreducibles carry the benchmark's labels. In S5, 4+ is the standard character and 5± have transposition values ±1; in SL2(5), 4o is inflated and 4s, 6s are spin; in SL2(3), 2o has determinant one; in Dic3, 2f is faithful. A threshold is the least D such that every d ≥ D is a member.

| Group | Nontrivial irreducibles in table order |
|---|---|
| A5 | 3a, 3b, 4, 5 |
| S5 | s, 4+, 4−, 5+, 5−, 6 |
| SL2(5) = 2.A5 | 2a, 2b, 3a, 3b, 4o, 4s, 5, 6s |
| PSL2(7) | 3a, 3b, 6, 7, 8 |
| A6 | 5a, 5b, 8a, 8b, 9, 10 |
| Q8 | l_a, l_b, l_c, 2 |
| SL2(3) | l_a, l_b, 2o, 2a, 2b, 3 |
| C3⋊C4 = Dic3 | s, l_a, l_b, 2o, 2f |
| S3 | s, 2 |

### 1.1 (a) The original-group failure and the passage to the faithful image

| Item | W19-6P1 | `a2dfcc8` | Audit |
|---|---|---|---|
| Reduction | Passes to Q = G/ker V and inflates; the preimage need not be abelian (*L117–L121* *(private archive)*, *L173–L182* *(private archive)*) | F = G/K_0 with scalar subgroup C = Z(V)/K_0; inflation ([L44](astra_w19_universal_analytic_tensor_stabilization.md#L44), [L63](astra_w19_universal_analytic_tensor_stabilization.md#L63)) | [derived] Same reduction. In G the inducing subgroups are full preimages and are in general neither abelian nor cyclic. |
| Linear counterexample | Sign of S5: abelian and cyclic thresholds infinite (*L270–L272* *(private archive)*) | Same ([L53](astra_w19_universal_analytic_tensor_stabilization.md#L53)) | [computed] ∞ in M_ab, M_cyc, C_ab and C_cyc; 1 in M_all, C_all and U_all. |
| Reducible counterexample | 1 ⊕ sgn: reduced power 2^(d−1)·sgn (*L273–L277* *(private archive)*) | Same ([L53](astra_w19_universal_analytic_tensor_stabilization.md#L53)) | [computed] (1 + sgn)^d = 2^(d−1)(1 + sgn) for d < 30. |
| Nonlinear counterexample | None | S3 doublet inflated to A5 × S3 ([L53](astra_w19_universal_analytic_tensor_stabilization.md#L53)) | [computed] Group built from scratch (628 subgroups). The scalar subgroup of the doublet is its kernel A5. No nonzero abelian generator is supported on the trivial scalar slice {sign, doublet}, so by nonnegativity no reduced power lies in M_ab (confirmed for d ≤ 40), while every one lies in C_all from d = 1. The same holds on GL2(3) for d ≤ 60, where the kernel is Q8. |
| Exact criterion inside the original group | None | Necessary and sufficient conditions for the cyclic and the abelian projected cone ([L71–L93](astra_w19_universal_analytic_tensor_stabilization.md#L71-L93)) | [computed] 1,286 family tests on 643 representations of 15 groups reach all nine rows of the criterion and agree with exact membership on 46 ≤ d ≤ 60 without exception. The proof was read, not derived again. |
| Faithful example where cyclic subgroups fail | C2 × A5 with ε ⊗ V_3 (*L260–L268* *(private archive)*) | None; cyclic sufficiency is shown for SL2(5) ([L69](astra_w19_universal_analytic_tensor_stabilization.md#L69)) | [derived] [computed] Every odd power fails M_cyc, while M_ab and C_ab have thresholds 4 and 5 (K25). |

**Adjudication.** Convergent. W19-6P1 catches the failure, names the nonabelian scalar preimage as its cause (*L797* *(private archive)*) and repairs it exactly as the benchmark does. The benchmark is more complete inside the original group. W19-6P1 adds the complementary fact that noncyclic abelian subgroups are sometimes necessary. The prompt's expectation that the abelian slice argument works in G itself ([prompt L27](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md#L27)) is false, and both documents say so. [`criterion`](../checks/fable_audit_w19_6p1_check.py#L2927-L3025), [`c2a5`](../checks/fable_audit_w19_6p1_check.py#L2808-L2837)

### 1.2 (b) The literal projected cone and the entire-Hecke cone

Both documents keep the two cones apart and give the same reason: a projected trivial induction is a Dedekind quotient ζ_{E^H}/ζ_K of a possibly non-normal extension, which the archive's Quotient statement leaves open (*L51–L62* *(private archive)*, [benchmark L26](astra_w19_universal_analytic_tensor_stabilization.md#L26), [`DedekindConjecture.lean` L10–L13](../../statements_only/statements_only/DedekindConjecture.lean#L10-L13)).

| A5, order 3a, 3b, 4, 5 | W19-6P1 | `a2dfcc8` | Audit |
|---|---|---|---|
| Projected cone M_all | 4,4,1,1 (*L72–L75* *(private archive)*) | 4,4,1,1 ([L8](astra_w19_universal_analytic_tensor_stabilization.md#L8)) | 4,4,1,1 |
| Entire-Hecke cone C_all = B_all | 4,4,2,1 (*L68–L72* *(private archive)*) | 4,4,2,1 ([L8](astra_w19_universal_analytic_tensor_stabilization.md#L8)) | 4,4,2,1 |
| Raw cone U_all | not stated | 4,4,2,1 ([L130](astra_w19_universal_analytic_tensor_stabilization.md#L130)) | 4,4,2,1 |

[computed] χ_4 lies in M_all at d = 1 through Ind from A4 of 1, minus 1, with stabiliser of order 12 and multiplicity one, and it does not lie in C_all at d = 1. The prompt attaches its sanity check 4, 4, 2, 1 to the projected cone ([prompt L24](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md#L24), [prompt L46](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md#L46)); both documents correct the third entry to 1 there and keep 2 for the entire-Hecke cone. **Adjudication.** Convergent, with the same example and the same numbers. [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259), [`realaxis`](../checks/fable_audit_w19_6p1_check.py#L2445-L2490)

### 1.3 (c) All 63 threshold cells and the pole cutoffs

[computed] A cell is one group in one system, and its entries follow the table order above. The audit column was computed without reference to either document: a member certificate at each threshold, an integer Farkas functional one step below (185 of them), an exact LP for every exponent below the tail cutoff (1,119 simplex runs in all) and a tail certificate from the cutoff on. A dot marks an entry that W19-6P1 does not state. [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259)

| Group | System | `a2dfcc8` | W19-6P1 | Audit | Agreement |
|---|---|---|---|---|---|
| A5 | M_all | 4,4,1,1 | 4,4,1,1 | 4,4,1,1 | three-way |
|  | M_ab | 4,4,2,2 | 4,4,2,2 | 4,4,2,2 | three-way |
|  | M_cyc | 4,4,2,2 | 4,4,2,2 | 4,4,2,2 | three-way |
|  | C_all = B_all | 4,4,2,1 | 4,4,2,1 | 4,4,2,1 | three-way |
|  | C_ab = B_ab | 6,6,2,2 | 6,6,2,2 | 6,6,2,2 | three-way |
|  | C_cyc = B_cyc | 6,6,2,2 | 6,6,2,2 | 6,6,2,2 | three-way |
|  | U_all | 4,4,2,1 | not stated | 4,4,2,1 | benchmark = audit |
| S5 | M_all | 1,1,2,2,1,1 | 1,1,2,2,1,1 | 1,1,2,2,1,1 | three-way |
|  | M_ab | ∞,4,4,2,2,2 | ∞,4,4,2,2,2 | ∞,4,4,2,2,2 | three-way |
|  | M_cyc | ∞,4,4,2,2,3 | ∞,4,4,2,2,3 | ∞,4,4,2,2,3 | three-way |
|  | C_all = B_all | 1,4,2,2,2,1 | 1,4,2,2,2,1 | 1,4,2,2,2,1 | three-way |
|  | C_ab = B_ab | ∞,5,5,2,2,3 | ∞,5,5,2,2,3 | ∞,5,5,2,2,3 | three-way |
|  | C_cyc = B_cyc | ∞,5,5,2,2,3 | ∞,5,5,2,2,3 | ∞,5,5,2,2,3 | three-way |
|  | U_all | 1,2,2,2,2,1 | not stated | 1,2,2,2,2,1 | benchmark = audit |
| SL2(5) = 2.A5 | M_all | 12,12,4,4,1,2,1,1 | 12,12,4,4,1,2,1,1 | 12,12,4,4,1,2,1,1 | three-way |
|  | M_ab | 12,12,4,4,2,2,2,1 | 12,12,4,4,2,2,2,1 | 12,12,4,4,2,2,2,1 | three-way |
|  | M_cyc | 12,12,4,4,2,2,2,1 | 12,12,4,4,2,2,2,1 | 12,12,4,4,2,2,2,1 | three-way |
|  | C_all = B_all | 12,12,4,4,2,2,1,1 | 12,12,4,4,2,2,1,1 | 12,12,4,4,2,2,1,1 | three-way |
|  | C_ab = B_ab | 17,17,6,6,2,2,2,1 | 17,17,6,6,2,2,2,1 | 17,17,6,6,2,2,2,1 | three-way |
|  | C_cyc = B_cyc | 17,17,6,6,2,2,2,1 | 17,17,6,6,2,2,2,1 | 17,17,6,6,2,2,2,1 | three-way |
|  | U_all | 12,12,4,4,2,2,1,1 | not stated | 12,12,4,4,2,2,1,1 | benchmark = audit |
| PSL2(7) | M_all | 4,4,1,1,1 | 4,4,1,1,1 | 4,4,1,1,1 | three-way |
|  | M_ab | 6,6,2,2,2 | 6,6,2,2,2 | 6,6,2,2,2 | three-way |
|  | M_cyc | 6,6,3,2,2 | 6,6,3,2,2 | 6,6,3,2,2 | three-way |
|  | C_all = B_all | 6,6,2,1,1 | 6,6,2,1,1 | 6,6,2,1,1 | three-way |
|  | C_ab = B_ab | 7,7,4,2,2 | 7,7,4,2,2 | 7,7,4,2,2 | three-way |
|  | C_cyc = B_cyc | 7,7,4,2,2 | 7,7,4,2,2 | 7,7,4,2,2 | three-way |
|  | U_all | 6,6,2,1,1 | not stated | 6,6,2,1,1 | benchmark = audit |
| A6 | M_all | 1,1,3,3,1,1 | 1,1,3,3,1,1 | 1,1,3,3,1,1 | three-way |
|  | M_ab | 4,4,3,3,2,2 | 4,4,3,3,2,2 | 4,4,3,3,2,2 | three-way |
|  | M_cyc | 4,4,3,3,2,3 | 4,4,3,3,2,3 | 4,4,3,3,2,3 | three-way |
|  | C_all = B_all | 5,5,3,3,2,3 | 5,5,3,3,2,3 | 5,5,3,3,2,3 | three-way |
|  | C_ab = B_ab | 6,6,4,4,2,3 | 6,6,4,4,2,3 | 6,6,4,4,2,3 | three-way |
|  | C_cyc = B_cyc | 7,7,4,4,2,3 | 7,7,4,4,2,3 | 7,7,4,4,2,3 | three-way |
|  | U_all | 2,2,3,3,2,1 | not stated | 2,2,3,3,2,1 | benchmark = audit |
| Q8 | M_all | 1,1,1,1 | ·,·,·,1 | 1,1,1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | M_ab | 1,1,1,1 | ·,·,·,1 | 1,1,1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | M_cyc | 1,1,1,1 | ·,·,·,1 | 1,1,1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_all = B_all | 1,1,1,1 | ·,·,·,1 | 1,1,1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_ab = B_ab | ∞,∞,∞,1 | ·,·,·,1 | ∞,∞,∞,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_cyc = B_cyc | ∞,∞,∞,1 | ·,·,·,1 | ∞,∞,∞,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | U_all | 1,1,1,1 | not stated | 1,1,1,1 | benchmark = audit |
| SL2(3) | M_all | 1,1,2,2,2,1 | ·,·,2,2,2,· | 1,1,2,2,2,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | M_ab | ∞,∞,2,2,2,1 | ·,·,2,2,2,· | ∞,∞,2,2,2,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | M_cyc | ∞,∞,2,2,2,1 | ·,·,2,2,2,· | ∞,∞,2,2,2,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_all = B_all | 1,1,2,2,2,1 | ·,·,2,2,2,· | 1,1,2,2,2,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_ab = B_ab | ∞,∞,2,2,2,1 | ·,·,2,2,2,· | ∞,∞,2,2,2,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_cyc = B_cyc | ∞,∞,2,2,2,1 | ·,·,2,2,2,· | ∞,∞,2,2,2,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | U_all | 1,1,2,2,2,1 | not stated | 1,1,2,2,2,1 | benchmark = audit |
| C3⋊C4 = Dic3 | M_all | 1,1,1,1,1 | ·,·,·,·,1 | 1,1,1,1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | M_ab | 1,∞,∞,1,1 | ·,·,·,·,1 | 1,∞,∞,1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | M_cyc | 1,∞,∞,1,1 | ·,·,·,·,1 | 1,∞,∞,1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_all = B_all | 1,1,1,1,1 | ·,·,·,·,1 | 1,1,1,1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_ab = B_ab | ∞,∞,∞,1,1 | ·,·,·,·,1 | ∞,∞,∞,1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_cyc = B_cyc | ∞,∞,∞,1,1 | ·,·,·,·,1 | ∞,∞,∞,1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | U_all | 1,1,1,1,1 | not stated | 1,1,1,1,1 | benchmark = audit |
| S3 | M_all | 1,1 | ·,1 | 1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | M_ab | 1,1 | ·,1 | 1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | M_cyc | 1,1 | ·,1 | 1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_all = B_all | 1,1 | ·,1 | 1,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_ab = B_ab | ∞,1 | ·,1 | ∞,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | C_cyc = B_cyc | ∞,1 | ·,1 | ∞,1 | three-way on the doublet; benchmark = audit elsewhere |
|  | U_all | 1,1 | not stated | 1,1 | benchmark = audit |

**Count.** 63 cells and 322 numbers in the benchmark, all reproduced. W19-6P1 states 30 cells in full (174 numbers) and the faithful-doublet entries of 24 further cells (36 numbers); all 210 agree. It does not state the raw cone (9 cells) or the remaining entries of the four local groups, 112 numbers in all, which rest on the benchmark and the audit. **Adjudication.** No discrepancy in any cell.

| Group | m_max, `a2dfcc8` | m_max, W19-6P1 | m_max, audit | Integer witnesses at m_max + 1 | Witness of W19-6P1 | Witness of `a2dfcc8` |
|---|---:|---:|---:|---|---|---|
| A5 | 2 | 2 | 2 | 1 | (1,1,1,−1,0) | (1,1,1,−1,0) |
| S5 | 2 | 2 | 2 | 2 | (0,1,−1,0,0,0,1) in its own order (1, sign, 4−, 4+, 5+, 5−, 6) | (1,0,−1,0,0,0,1) |
| SL2(5) = 2.A5 | 1 | 1 | 1 | 4 | (0,−1,0,0,0,0,1,0,0) | (0,−1,0,0,0,0,1,0,0) |
| PSL2(7) | 2 | 2 | 2 | 1 | (1,0,0,−1,0,1) | (1,0,0,−1,0,1) |
| A6 | 4 | 4 | 4 | 10 | (0,1,0,−1,1,0,0) | (2,0,1,1,1,−2,0) |
| Q8 | ∞ | not stated | ∞ | none (every irreducible is monomial) | – | – |
| SL2(3) | 1 | not stated | 1 | 3 | – | (0,0,0,−1,1,1,0) |
| C3⋊C4 = Dic3 | ∞ | not stated | ∞ | none (every irreducible is monomial) | – | – |
| S3 | ∞ | not stated | ∞ | none (every irreducible is monomial) | – | – |

[computed] The cyclic inequalities bound the sum of squared orders by m², so the integer search on the degree hyperplane is exhaustive. Every quoted witness is among the solutions found. For S5 and A6 the two documents quote different witnesses, and both are valid. W19-6P1's S5 witness is written in its own row order, where 4− precedes 4+; read in the benchmark's order it violates an inequality. The cutoffs are sharp for the order inequalities only, as both documents state. [`poles`](../checks/fable_audit_w19_6p1_check.py#L2382-L2406)

### 1.4 (d) The explicit bounds

[derived] Both bounds are correct. The benchmark's: on a slice a dual functional f satisfies a bound of size (1 + N)·f(1) off the scalar subgroup, where N is the order of the projective image, so the error term is at most (N² − 1)γ^d times the main term, and (N² − 1)γ^d ≤ 1 suffices ([benchmark L55–L61](astra_w19_universal_analytic_tensor_stabilization.md#L55-L61)). W19-6P1's: the normalized reduced power is within √(1 − z/q)·γ^d of (z/q)·u_r, so it lies in the slice cone once (q/z)·√(1 − z/q)·γ^d is below the inradius δ at u_r; Hadamard gives δ ≥ (q/z)^(−(k−1)/2), and −log γ ≥ 8/(n²q²) (*L186–L226* *(private archive)*). The prompt asked for a bound in the order of G, the degree, the spectral gap and the inradius ([prompt L44](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md#L44)); W19-6P1 answers in those terms, and the benchmark's bound needs no inradius.

[computed] On the 30 faithful nonlinear rows of the nine groups, with N = q/z:

- threshold(C_cyc) ≤ D(δ) ≤ D(Hadamard) ≤ D(coarse), and threshold(C_ab) ≤ the benchmark's bound, in every row;
- with the exact inradius, W19-6P1's bound is at most the benchmark's in all 30 rows and exceeds the true cyclic threshold by at most 5;
- W19-6P1's closed forms are weaker: the Hadamard form exceeds the benchmark's bound in 24 rows, equals it in 5 (the doublets of Q8, SL2(3) and C3⋊C4) and is smaller in one (S3: 4 against 6); the coarse form lies between 49 and 33,374,210 outside Q8;
- neither bound is sharp: the spin doublet has thresholds 12 (full Hecke) and 17 (cyclic Hecke), against 22 (W19-6P1 with the exact inradius), 39 (benchmark) and 49 (W19-6P1, Hadamard form).

| Group | Irreducible | n | N = q/z | γ | δ² | Threshold, C_all | Threshold, C_cyc | W19-6P1, exact δ | W19-6P1, Hadamard | W19-6P1, coarse | `a2dfcc8` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A5 | 3a | 3 | 60 | 0.5393 | 1/3 | 4 | 6 | 8 | 17 | 41,456 | 14 |
| A5 | 3b | 3 | 60 | 0.5393 | 1/3 | 4 | 6 | 8 | 17 | 41,456 | 14 |
| A5 | 4 | 4 | 60 | 0.2500 | 1/3 | 2 | 2 | 4 | 8 | 73,699 | 6 |
| A5 | 5 | 5 | 60 | 0.2000 | 1/3 | 1 | 2 | 3 | 7 | 115,154 | 6 |
| S5 | 4+ | 4 | 120 | 0.5000 | 1/4 | 4 | 5 | 8 | 25 | 482,580 | 14 |
| S5 | 4− | 4 | 120 | 0.5000 | 1/4 | 2 | 5 | 8 | 25 | 482,580 | 14 |
| S5 | 5+ | 5 | 120 | 0.2000 | 1/4 | 2 | 2 | 4 | 11 | 754,030 | 6 |
| S5 | 5− | 5 | 120 | 0.2000 | 1/4 | 2 | 2 | 4 | 11 | 754,030 | 6 |
| S5 | 6 | 6 | 120 | 0.3333 | 1/4 | 1 | 3 | 5 | 16 | 1,085,804 | 9 |
| SL2(5) = 2.A5 | 2a | 2 | 60 | 0.8090 | 1/3 | 12 | 17 | 22 | 49 | 73,699 | 39 |
| SL2(5) = 2.A5 | 2b | 2 | 60 | 0.8090 | 1/3 | 12 | 17 | 22 | 49 | 73,699 | 39 |
| SL2(5) = 2.A5 | 4s | 4 | 60 | 0.2500 | 1/3 | 2 | 2 | 4 | 8 | 294,793 | 6 |
| SL2(5) = 2.A5 | 6s | 6 | 60 | 0.1667 | 1/3 | 1 | 1 | 3 | 6 | 663,284 | 5 |
| PSL2(7) | 3a | 3 | 168 | 0.4714 | 1/3 | 6 | 7 | 8 | 21 | 488,089 | 14 |
| PSL2(7) | 3b | 3 | 168 | 0.4714 | 1/3 | 6 | 7 | 8 | 21 | 488,089 | 14 |
| PSL2(7) | 6 | 6 | 168 | 0.3333 | 1/3 | 2 | 4 | 6 | 14 | 1,952,354 | 10 |
| PSL2(7) | 7 | 7 | 168 | 0.1429 | 1/3 | 1 | 2 | 3 | 8 | 2,657,370 | 6 |
| PSL2(7) | 8 | 8 | 168 | 0.1250 | 1/3 | 1 | 2 | 3 | 8 | 3,470,851 | 5 |
| A6 | 5a | 5 | 360 | 0.4000 | 1/8 | 5 | 7 | 8 | 23 | 8,343,553 | 13 |
| A6 | 5b | 5 | 360 | 0.4000 | 1/8 | 5 | 7 | 8 | 23 | 8,343,553 | 13 |
| A6 | 8a | 8 | 360 | 0.2023 | 1/8 | 3 | 4 | 5 | 13 | 21,359,495 | 8 |
| A6 | 8b | 8 | 360 | 0.2023 | 1/8 | 3 | 4 | 5 | 13 | 21,359,495 | 8 |
| A6 | 9 | 9 | 360 | 0.1111 | 1/8 | 2 | 2 | 4 | 10 | 27,033,110 | 6 |
| A6 | 10 | 10 | 360 | 0.2000 | 1/8 | 3 | 3 | 5 | 13 | 33,374,210 | 8 |
| Q8 | 2 | 2 | 4 | 0.0000 | 1/3 | 1 | 1 | 1 | 1 | 1 | 1 |
| SL2(3) | 2o | 2 | 12 | 0.5000 | 1/3 | 2 | 2 | 5 | 8 | 1,432 | 8 |
| SL2(3) | 2a | 2 | 12 | 0.5000 | 1/3 | 2 | 2 | 5 | 8 | 1,432 | 8 |
| SL2(3) | 2b | 2 | 12 | 0.5000 | 1/3 | 2 | 2 | 5 | 8 | 1,432 | 8 |
| C3⋊C4 = Dic3 | 2f | 2 | 6 | 0.5000 | 1/2 | 1 | 1 | 3 | 6 | 259 | 6 |
| S3 | 2 | 2 | 6 | 0.5000 | 1/2 | 1 | 1 | 3 | 4 | 49 | 6 |

**Adjudication.** The two documents prove different valid bounds. The benchmark's is the better closed form. W19-6P1's is tighter when the inradius is computed, which requires the facet list of each slice cone. [`bounds`](../checks/fable_audit_w19_6p1_check.py#L2741-L2804)

### 1.5 The spin doublets of SL2(5)

[computed] In the order 2a, 2b, 3a, 3b, 4o, 4s, 5, 6s:

- The reduced eleventh power of 2a is (133,44,0,0,0,176,0,165). The benchmark's integer functional (−1,−1,1,−1,0,−1,1,2) is nonnegative on all 30 centered generators and pairs to −23 ([benchmark L140](astra_w19_universal_analytic_tensor_stabilization.md#L140)). So d = 11 fails in M_all, hence in the smaller cones M_ab, M_cyc and C_all; it fails in U_all as well.
- At d = 12 the target is (0,0,165,309,209,0,341,0), and the benchmark's decomposition 132·(5) + 353/2·(3b+4o+5) + 65/2·(3a+4o+5) + 265/2·(3a+3b) is exact; each bracket is the induction of a nontrivial linear character ([L140–L145](astra_w19_universal_analytic_tensor_stabilization.md#L140-L145)).
- At d = 13 the benchmark's cyclic certificate is exact, and each of its four rows is a nontrivial cyclic induction.
- The failing exponents are exactly 1–11 in M_all, M_ab, M_cyc, C_all and U_all, and 1–12, 14 and 16 in C_ab and C_cyc. Hence the thresholds are 12 and 17, and every odd d ≥ 13 lies in the cyclic entire-Hecke cone. Exact LPs confirm the pattern for d ≤ 60, and the tail certificates take over at d = 19 on the even slice and d = 15 on the odd one.
- The benchmark reports 36 as the cutoff of its entire-Hecke tail for either doublet. The audit obtains the same number from the same estimate: the least even k with (1 + 120)·Σ over g outside the centre of |χ(g)|^k ≤ 2·2^k. W19-6P1 quotes a tail start of 58 for this group (K34).

**Adjudication.** Convergent: 12, 12, 12, 12, 17, 17 in W19-6P1 (*L300–L301* *(private archive)*) and 12 in M_all, M_ab, M_cyc, B_all, U_all with 17 in B_ab, B_cyc in the benchmark ([L118](astra_w19_universal_analytic_tensor_stabilization.md#L118), [L132](astra_w19_universal_analytic_tensor_stabilization.md#L132)). The benchmark prints the certificates at d = 11, 12, 13; the response's Farkas functionals are in its package. Both prove that cyclic subgroups suffice here, because −I is the only involution (*L258* *(private archive)*, [L69](astra_w19_universal_analytic_tensor_stabilization.md#L69)). [`spin`](../checks/fable_audit_w19_6p1_check.py#L2296-L2354)

### 1.6 Holomorphy on the real interval (0,1) over Q

| Group | Non-monomial irreducibles | Certified on (0,1), `a2dfcc8` | Certified on (0,1), W19-6P1 | Audit: centred-only axes with stabiliser order | Audit: admits a negative order vector |
|---|---|---|---|---|---|
| A5 | 3a, 3b, 4 | 4 | 4 | 4 (order 12) | 3a, 3b |
| S5 | 4+, 4−, 5+, 5− | 4+, 5− | 4+, 5− | 4+ (order 24), 5− (order 20) | 4−, 5+ |
| SL2(5) = 2.A5 | 2a, 2b, 3a, 3b, 4o, 4s | 4o | 4o | 4o (order 24) | 2a, 2b, 3a, 3b, 4s |
| PSL2(7) | 3a, 3b, 6 | 6 | 6 | 6 (order 24) | 3a, 3b |
| A6 | 5a, 5b, 8a, 8b, 9 | 5a, 5b, 9 | 5a, 5b, 9 | 5a (order 60), 5b (order 60), 9 (order 36) | 8a, 8b |
| Q8 | none | none | not stated | none | none |
| SL2(3) | 2a, 2b, 2o | 2a, 2b | not stated | none | 2o |
| C3⋊C4 = Dic3 | none | none | not stated | none | none |
| S3 | none | none | not stated | none | none |

[computed] In every one of the nine groups an irreducible is monomial exactly when it is quasi-monomial. W19-6P1 uses real permutation identities Ind_H 1 = 1 + χ. The benchmark also allows a raw induction supported on 1, χ and the conjugate of χ; in the five large groups this adds nothing, and in SL2(3) it certifies 2a and 2b through their sum, induced from a cyclic subgroup of order 6. For every remaining non-monomial irreducible there is an integer vector, valid for all monomial inequalities, with −1 on its conjugate orbit, 0 on the trivial character and 1 elsewhere. **Adjudication.** Identical lists for the five common groups. The benchmark's remark that all three doublets of SL2(3) are entire by the tetrahedral theorem is an outside theorem and was not audited. [`realaxis`](../checks/fable_audit_w19_6p1_check.py#L2445-L2490)

### 1.7 Augmented cones

| Group | Necessary additional pure powers, `a2dfcc8` and audit | Axes still missing from M_all | Witness of W19-6P1 | Exceptional centered powers |
|---|---|---|---|---:|
| A5 | 3a^2, 3b^2 | 3a, 3b | (1,−1,0,1), negative at 3b | 4 |
| S5 | none | 4−, 5+ | (1,0,−1,0,0,1), negative at 4− | 0 |
| SL2(5) = 2.A5 | 2a^2, 2a^3, 2a^5, 2b^2, 2b^3, 2b^5 | 2a, 2b, 4s | (−1,−1,0,0,0,2,0,0), negative at 2a, 2b | 24 |
| PSL2(7) | 3a^2, 3a^3, 3b^2, 3b^3 | 3a, 3b | (0,−1,1,1,0), negative at 3b | 4 |
| A6 | 8a^2, 8b^2 | 8a, 8b | (0,1,1,−1,0,0), negative at 8b | 2 |
| Q8 | none | none | not stated | 0 |
| SL2(3) | none | 2o, 2a, 2b | not stated | 0 |
| C3⋊C4 = Dic3 | none | none | not stated | 0 |
| S3 | none | none | not stated | 0 |

[computed] The benchmark's exact generator description of M_all plus all reduced pure powers is reproduced for the nine groups ([L186–L194](astra_w19_universal_analytic_tensor_stabilization.md#L186-L194)). W19-6P1 gives no generator lists; it proves the general theorem of §2 and quotes one witness per group. Each witness is nonnegative on every centered generator and on every exceptional power, and is negative on an axis that the benchmark lists as missing. The table shows the witnesses in the table order above; the response prints the S5 witness as (1,−1,0,0,0,1) in its own order, where 4− precedes 4+. The total 34 of exceptional centered powers is the number in the response's custody section (*L844* *(private archive)*). In SL2(5) the squares of the doublets do recover the inflated axes 3a and 3b, so pure powers can recover an axis; they cannot recover one of least degree. [`pure`](../checks/fable_audit_w19_6p1_check.py#L2544-L2580)

| Additions to M_all: number of necessary generators | A5 | S5 | SL2(5) | PSL2(7) | A6 | Q8 | SL2(3) | Dic3 | S3 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Symmetric powers alone | 0 | 0 | 6 | 2 | 0 | 0 | 0 | 0 | 0 |
| Nonlinear tensor words of length at least two | 2 | 0 | 8 | 4 | 3 | 0 | 0 | 0 | 0 |
| Both families | 2 | 0 | 7 | 4 | 3 | 0 | 0 | 0 | 0 |
| Both families with nontrivial linear factors | 2 | 2 | 7 | 4 | 3 | 0 | 3 | 0 | 0 |

[computed] These four rows are the benchmark's ([L208–L213](astra_w19_universal_analytic_tensor_stabilization.md#L208-L213)) and are reproduced exactly. The finite reductions were built independently. The raw cyclic cone is stable under multiplication by any character, so the nonlinear words outside it form a finite tree: 9, 13, 83, 24, 23 words for A5, S5, SL2(5), PSL2(7), A6, the longest of length 11. Symmetric powers are polynomial on residue classes modulo the exponent, and forward-difference windows starting no later than degree 87 cover all later degrees. After both families the missing axes are 3a, 3b for A5; 4−, 5+ for S5; 2a, 2b for SL2(5); 3a, 3b for PSL2(7); 8a, 8b for A6; and all three doublets for SL2(3). The benchmark's duals with −1 on the axis and +1 elsewhere (+2 for the spin doublets) are valid on the whole nonlinear family. Sym³(2a) = 4s removes 4s. Taken unprojected, the list of necessary pure powers gains the fourth powers of the two spin doublets, and in the raw A5 cone the axes 3a, 3b and 4 stay separated. [`augmented`](../checks/fable_audit_w19_6p1_check.py#L2591-L2659)

**Adjudication.** No conflict. For S5 both documents note that a product with the sign closes the cone formally and proves nothing (*L557–L563* *(private archive)*, [L204](astra_w19_universal_analytic_tensor_stabilization.md#L204)). The general statement about pure powers is W19-6P1's alone; the exact counts for symmetric powers, words, twists and raw variants are the benchmark's alone.

### 1.8 Q8: analytic threshold 1 against geometric threshold 6

| Inertia setting | Analytic, W19-6P1 | Analytic, `a2dfcc8` | Analytic, audit | Geometric | Source of the geometric value |
|---|---:|---:|---:|---:|---|
| Q8 | 1 | 1 | 1 in all seven systems | 6 | [read] [dyadic record L5–L11](../wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md#L5-L11): six exactly for quaternion wild inertia |
| SL2(3), wild part Q8 | 2 | 2 | 2 in all seven systems | 6 | [read] same record |
| C3⋊C4, wild part C3 | 1 | 1 | 1 in all seven systems | 4 | [read] uniform value at p = 3: four suffices and is attained on two curves ([L109](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L109), [L259](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L259)); not tied to this inertia type (K59) |
| S3 | 1 | 1 | 1 in all seven systems | – | W19-6P1: not an elliptic inertia image, since the doublet has determinant sign (K61) |

[computed] The two documents refute stabilization of normalized Swan conductors with different examples, and both are right. W19-6P1 takes the curve y² = x³ + 2 over Q_2, the twist by 2 of a curve with good reduction, where inertia acts through a quadratic character with G_0 = G_1 = G_2 = C2 and G_3 = 1: the normalized Swan conductor is 2, 0, 2, 0, … (*L686–L711* *(private archive)*). The benchmark takes the faithful doublet of Q8 with G_0 = G_1 = Q8, G_2 = G_3 = C2, G_4 = 1: the normalized values are 3/2, 3/4, 3/2, 3/4, … ([benchmark L223–L228](astra_w19_universal_analytic_tensor_stabilization.md#L223-L228)). The audit recomputed both sequences from the invariant dimensions. That the benchmark's filtration occurs for an actual extension is its own citation and was not derived again. **Adjudication.** Convergent on the refutation; 1 ≠ 6 for Q8 is enough. [`local`](../checks/fable_audit_w19_6p1_check.py#L2679-L2737)

### 1.9 Register of divergences

Every difference between the two documents is one of scope. None is a contradiction.

| # | Topic | W19-6P1 | `a2dfcc8` | Adjudication |
|---|---|---|---|---|
| D1 | Explicit bound | D from the exact inradius, a Hadamard closed form and a coarse closed form | ⌈log(N² − 1)/(−log γ)⌉ | Both proved. §1.4. |
| D2 | Membership inside the original group | Three examples (sign, 1 ⊕ sgn, C2 × A5) | Necessary and sufficient criterion and the example A5 × S3 | Complementary. The criterion passes 1,286 exact tests; the C2 × A5 example is proved and recomputed. |
| D3 | Cone systems | Six | Seven: the raw cone U_all is added | U_all reproduced. Its absence from the response loses nothing analytic. |
| D4 | Groups in the threshold table | Five in full, four through their faithful doublets | Nine in full | All nine reproduced in full. |
| D5 | Pole cutoffs | Five groups | Nine groups | All nine reproduced; different valid witnesses for S5 and A6. |
| D6 | Real interval | Centered identities for five groups | Adds the pair mechanism, SL2(3) and the tetrahedral remark | Same lists on the common groups. |
| D7 | Pure powers | Universal theorem with proof, one witness per group | Exact generator lists for nine groups; the general question is left open | The theorem is correct and closes the benchmark's open item. §2. |
| D8 | Symmetric powers, tensor words, raw variants | Only Sym² and Sym³ of the spin doublet and the linear-twist remark | Exact counts of necessary generators | Counts reproduced. §1.7. |
| D9 | Swan conductors | A named elliptic curve with quadratic inertia | A quaternion filtration | Both sequences recomputed. §1.8. |
| D10 | S3 as inertia group | Excluded by the determinant | Computed as a triadic test | The exclusion is right; the threshold 1 is unaffected. |
| D11 | Certificates for the spin doublet | Thresholds only; functionals in the package | Printed functional at d = 11 and decompositions at d = 12, 13 | All printed certificates exact. §1.5. |
| D12 | Package counts | 19,143, 149 and 34 | Not stated | All three reproduced exactly (K33, K74). |
| D13 | Gate C layout | Seven claims by six anchors | One row per anchor | Same arrows. §4. |

## 2. Proof audit: the universal pure-power theorem of W19-6P1

**Statement (*L421–L443* *(private archive)*).** Let O be the orthant spanned by the nontrivial irreducibles and T the cone of all reduced pure powers χ^d − ⟨χ^d, 1⟩·1 with χ irreducible and d ≥ 2. For every finite group, C_all + T = O only if C_all = O, and M_all + T = O only if M_all = O. Call χ quasi-monomial if some multiple of χ is induced from a linear character.

[derived] Each step was derived again; all are correct.

1. **Axes.** All generators have nonnegative coordinates. So an axis lies in a cone exactly when a generator is a positive multiple of it, and a sum of generators lies on an axis only if every summand does.
2. **Part A (*L447–L471* *(private archive)*).** Let χ^d = a·1 + b·ψ with b > 0 and Ind_H θ = t·χ. The power of the monomial representation is monomial on (G/H)^d, and each orbit contributes an induced linear character supported on 1 and ψ. The diagonal orbit gives Ind_H θ^d; if θ^d ≠ 1 it has no trivial constituent and is a multiple of ψ. If θ^d = 1 then Ind_H 1 = 1 + k·ψ with k > 0, since k = 0 would make χ linear with χ^d trivial. There are 1 + k² double cosets. The orbit of a point with d − 1 equal entries has stabiliser character β_x = θ^(−1)·θ^x on H ∩ xHx^(−1), and Mackey's formula gives t² = number of x with β_x = 1. Since t² = 1 + k² has no solution in positive integers, some β_x is nontrivial, and its induction is a multiple of ψ. In both cases ψ is quasi-monomial.
3. **Part B (*L473–L500* *(private archive)*).** Let χ^d = a·1 + b·ψ with ψ not quasi-monomial, n = χ(1), m = ψ(1). Then χ is nonlinear. If a = 0, the norm of χ^d is b² ≤ n^(2d−2) and n^d = b·m, so m ≥ n, with equality only if χ vanishes off its scalar subgroup, in which case χ is quasi-monomial and Part A contradicts the hypothesis. If a > 0, χ has a zero by Burnside's theorem, so −a/b is a rational algebraic integer and a = c·b; degree and norm give n²(c² + 1) ≤ (c + m)², and m ≤ n would force (n² − 1)·c ≤ 2n, impossible for n ≥ 3 and leading to 2^d = 3b for n = 2. Hence m > n.
4. **Part C (*L502–L524* *(private archive)*).** An axis of M_all outside C_all comes from Ind_H 1 = 1 + t·χ. The values of χ are then rational integers at least −1/t; for t ≥ 2 they would all be nonnegative, against the zero average. So t = 1 and χ is an irreducible deleted permutation character of degree n = N − 1 ≥ 2. The projected coordinatewise product is a nonzero map from U ⊗ U to U, so χ occurs in χ², the trivial character occurs once, and n² = 1 + k·n is impossible; so χ² has a second nontrivial constituent, and so has every higher power because χ^d contains χ^(d−1).
5. **Part D (*L526–L530* *(private archive)*).** Take a missing axis ψ of least degree and suppose the enlarged cone contains it. By step 1 some reduced power χ^d is a positive multiple of ψ. By Part B, χ has smaller degree, so its axis is not missing. If χ is quasi-monomial, Part A makes ψ quasi-monomial; if χ is a deleted permutation character, Part C gives a second constituent. Either way a contradiction. A linear χ only produces linear characters, which are never missing.

[computed] The statement and its three structural steps were tested on 13 groups, the nine of the benchmark and C2 × A5, GL2(3), SL2(8), PSL2(11). In all 10 groups with a proper centered cone the pure powers leave it proper, and every missing axis of least degree persists. The set of axes of C_all equals the set of quasi-monomial irreducibles, and M_all adds exactly the deleted permutation characters (K50). Parts A and B hold on each of the 94 reduced powers supported on one irreducible that occur up to d = 14 in the nine groups and up to the tail cutoff in the other four; Part C holds on every deleted permutation character. [`pure`](../checks/fable_audit_w19_6p1_check.py#L2544-L2580), [`sweep`](../checks/fable_audit_w19_6p1_check.py#L3057-L3100)

| Group | Order | Deleted permutation axes | Missing from C_all | Missing from C_all + T | Missing from M_all | Missing from M_all + T | Exceptional centered powers |
|---|---:|---|---|---|---|---|---:|
| A5 | 60 | 4 | 3a, 3b, 4 | 3a, 3b, 4 | 3a, 3b | 3a, 3b | 4 |
| S5 | 120 | 4+, 5− | 4+, 4−, 5+, 5− | 4+, 4−, 5+, 5− | 4−, 5+ | 4−, 5+ | 0 |
| SL2(5) = 2.A5 | 120 | 4o | 2a, 2b, 3a, 3b, 4o, 4s | 2a, 2b, 4o, 4s | 2a, 2b, 3a, 3b, 4s | 2a, 2b, 4s | 24 |
| PSL2(7) | 168 | 6 | 3a, 3b, 6 | 3a, 3b, 6 | 3a, 3b | 3a, 3b | 4 |
| A6 | 360 | 5a, 5b, 9 | 5a, 5b, 8a, 8b, 9 | 5a, 5b, 8a, 8b, 9 | 8a, 8b | 8a, 8b | 2 |
| Q8 | 8 | none | none | none | none | none | 0 |
| SL2(3) | 24 | none | 2o, 2a, 2b | 2o, 2a, 2b | 2o, 2a, 2b | 2o, 2a, 2b | 0 |
| C3⋊C4 = Dic3 | 12 | none | none | none | none | none | 0 |
| S3 | 6 | none | none | none | none | none | 0 |
| C2×A5 | 120 | 4 | 3a, 3b, 4, e3a, e3b, e4 | 3a, 3b, 4, e3a, e3b, e4 | 3a, 3b, e3a, e3b, e4 | 3a, 3b, e3a, e3b, e4 | 8 |
| GL2(3) | 48 | none | 2b, 2c | 2b, 2c | 2b, 2c | 2b, 2c | 2 |
| SL2(8) | 504 | 8 | 7a, 7b, 7c, 7d, 8 | 7a, 7b, 7c, 7d, 8 | 7a, 7b, 7c, 7d | 7a, 7b, 7c, 7d | 8 |
| PSL2(11) | 660 | 10a, 11 | 5a, 5b, 10a, 10b, 11 | 5a, 5b, 10a, 10b, 11 | 5a, 5b, 10b | 5a, 5b, 10b | 4 |

**Bearing on the benchmark.** Its List A states that a classification of pure-power closure for every non-monomial group is not established ([benchmark L265](astra_w19_universal_analytic_tensor_stabilization.md#L265)). The theorem answers this: closure never happens unless the cone was already full. It also explains the benchmark's tables, where every surviving axis set contains the axes of least degree. The result is specific to pure powers; with a nontrivial linear factor the cone of S5 closes formally (K52).

## 3. Claim ledger of W19-6P1

Evidence tags: [computed] recomputed by the verifier stage named; [derived] proved again by hand in this audit; [read] checked against the cited source. Line numbers refer to the pinned response.

| ID | Lines | Claim | Verdict | Check | Evidence and adjudication |
|---|---|---|---|---|---|
| K01 | *L3–L10* *(private archive)* | Universal theorem: for every finite Galois E/K and every genuine finite-dimensional representation V, reducible ones included, there is an explicitly bounded D such that L(s, V^⊗d) divided by ζ_K(s) to the power dim (V^⊗d)^G is entire for every d ≥ D. | **VERIFIED** | [derived] proof audit of K11–K22; [computed] [`criterion`](../checks/fable_audit_w19_6p1_check.py#L2927-L3025), [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259) | The chain K14–K17 and K22 is complete and correct. 643 irreducible and reducible representations of 15 groups lie in C_all for every 46 ≤ d ≤ 60, and every finite threshold of the nine-group table has an exact certificate for all larger d. Same theorem as [benchmark L3–L6](astra_w19_universal_analytic_tensor_stabilization.md#L3-L6). |
| K02 | *L12* *(private archive)* | Adjoining all reduced pure irreducible tensor powers preserves properness of C_all and of the centered cone M_all. | **VERIFIED** | [derived] §2 below; [computed] [`pure`](../checks/fable_audit_w19_6p1_check.py#L2544-L2580), [`sweep`](../checks/fable_audit_w19_6p1_check.py#L3057-L3100) | Proof audited step by step (K43–K48). On 13 groups of orders 6 to 660 properness is unchanged and every missing axis of least degree survives. |
| K03 | *L14* *(private archive)* | Exact eventual thresholds are certified for all irreducibles of A5, S5, SL2(5), PSL2(7) and A6 under the six combinations of subgroup family and cone convention. | **VERIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259) | All 174 numbers of the table are reproduced (K28–K32). |
| K04 | *L16* *(private archive)* | Equality of the geometric and analytic thresholds is refuted: the faithful doublet of Q8 has analytic threshold 1 against the stipulated geometric 6, and an elliptic quadratic twist has permanently oscillating normalized Swan conductors. | **VERIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259), [`local`](../checks/fable_audit_w19_6p1_check.py#L2679-L2737); [read] [`records`](../checks/fable_audit_w19_6p1_check.py#L2126-L2146) | Analytic value 1 in all seven systems. Six for quaternion wild inertia is the statement of the [dyadic record L5–L11](../wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md#L5-L11). Swan sequence 2, 0, 2, 0, … recomputed (K63). |
| K05 | *L18* *(private archive)* | Open: the d = 1 Artin and Dedekind assertions, ERH and an exhaustive real-axis classification. The pole bounds are sharp for the monomial order constraints only; the witnesses are not realized Artin poles. | **VERIFIED** | [read] | Accurate statement of scope, consistent with K39, K42, K65, K67, K68 and with the benchmark's List A ([benchmark L261–L266](astra_w19_universal_analytic_tensor_stabilization.md#L261-L266)). |
| K06 | *L20–L29* *(private archive)*, *L532* *(private archive)* | Deliverables: a full report, exact tables, a separate centered-extension proof and a self-contained 64-file certificate package with a stated SHA-256. | **QUALIFIED** | not in custody | Only the response text is in custody. Its file links are internal references of the chat session. No statement of this audit uses those files: every mathematical claim was proved again or recomputed. |
| K07 | *L37–L60* *(private archive)* | Two cones for a subgroup family F: C_F, generated by inductions of nontrivial linear characters, and the centered cone M_F, generated by Ind_H θ minus its trivial part for every linear θ. A nontrivial linear induction has an entire Artin–Hecke L-function; a centered trivial induction is ζ_{E^H}/ζ_K, whose entirety cannot be assumed. | **VERIFIED** | [derived] | Same split as the benchmark's B_F and M_F ([benchmark L18–L26](astra_w19_universal_analytic_tensor_stabilization.md#L18-L26)). The quotient is the Dedekind Quotient statement for a possibly non-normal extension. |
| K08 | *L62* *(private archive)* | `DedekindConjecture.lean` lines 10 and 13 impose no normality hypothesis. | **VERIFIED** | [read] [`custody`](../checks/fable_audit_w19_6p1_check.py#L2042-L2084) | [`DedekindConjecture.lean` L10–L13](../../statements_only/statements_only/DedekindConjecture.lean#L10-L13): line 10 is `def Quotient : Prop`, line 13 the zeta identity, and lines 10–13 contain neither `IsGalois` nor `Normal`. |
| K09 | *L64–L75* *(private archive)* | χ_4 = Ind from A4 to A5 of 1, minus 1. The A5 thresholds are (4,4,2,1) on C_all and (4,4,1,1) on the centered cone. | **VERIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259), [`realaxis`](../checks/fable_audit_w19_6p1_check.py#L2445-L2490), [`mutations`](../checks/fable_audit_w19_6p1_check.py#L3134-L3260) | Exact. The stabiliser has order 12 and multiplicity one. This corrects the prompt, whose sanity check 4, 4, 2, 1 ([prompt L46](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md#L46)) is attached to the centered cone ([prompt L24](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md#L24)). The benchmark makes the identical correction ([benchmark L8](astra_w19_universal_analytic_tensor_stabilization.md#L8)). |
| K10 | *L77* *(private archive)* | Interior means interior of the real polyhedral cone; a finitely generated cone over the nonnegative rationals has empty Euclidean interior in positive dimension; rational targets have rational certificates. | **VERIFIED** | [derived] | Standard. A feasible rational linear system has a rational basic solution, and every certificate printed by the verifier is rational or integral. |
| K11 | *L81–L91* *(private archive)* | The prompt's proof that reg − 1 is interior to M_cyc is correct with real coefficients on complex characters; χ and its conjugate are not identified. | **VERIFIED** | [derived]; [computed] [`bounds`](../checks/fable_audit_w19_6p1_check.py#L2741-L2804) | The Fourier coefficients on a cyclic group are real and nonnegative by reciprocity and sum to zero. Same reading as [benchmark L30](astra_w19_universal_analytic_tensor_stabilization.md#L30). |
| K12 | *L93–L111* *(private archive)* | Stronger statement: reg_G − 1_G is interior to C_cyc(G), the cone of inductions of nontrivial cyclic characters, for every finite group. | **VERIFIED** | [derived]; [computed] [`bounds`](../checks/fable_audit_w19_6p1_check.py#L2741-L2804) | Proof complete: Re f(g) ≤ f(1) on each cyclic subgroup, averaging gives f(1) ≥ 0, and equality kills every coefficient at a generator. For the nine groups the complete facet list of C_cyc is strictly positive on reg − 1. Same statement and same idea as [benchmark L32–L40](astra_w19_universal_analytic_tensor_stabilization.md#L32-L40). |
| K13 | *L113* *(private archive)* | Compatible with Lemke Oliver–Thorner–Zaman, Lemma 5.1. | **VERIFIED** | [read] source | [arXiv:2012.14422](https://arxiv.org/abs/2012.14422), version 3, Lemma 5.1 (attributed to Brauer): reg − 1 is a sum over g ≠ 1 of positive rational multiples of inductions of nontrivial characters of ⟨g⟩. |
| K14 | *L117–L131* *(private archive)* | After passing to Q = G/ker V: χ_V(g) has modulus n exactly when g acts as a scalar; the scalar subgroup Z is central and cyclic; V restricted to Z is nω with ω faithful. | **VERIFIED** | [derived]; [computed] [`bounds`](../checks/fable_audit_w19_6p1_check.py#L2741-L2804), [`criterion`](../checks/fable_audit_w19_6p1_check.py#L2927-L3025) | Equality in the triangle inequality for unitary eigenvalues. The benchmark makes the same reduction ([benchmark L44–L49](astra_w19_universal_analytic_tensor_stabilization.md#L44-L49)). |
| K15 | *L133–L156* *(private archive)* | Each slice vector u_r = Ind_Z^Q ω^r − δ_{r,0}·1 is interior to the cone generated on its slice by the inductions from Z⟨g⟩ of the nontrivial extensions of ω^r. | **VERIFIED** | [derived]; [computed] [`bounds`](../checks/fable_audit_w19_6p1_check.py#L2741-L2804) | For r ≠ 0 the extension-sum identity, the averaging and the Fourier spanning argument are correct; for r = 0 the cyclic theorem on Q/Z inflates. The exact inradius at u_r is positive on every slice of the 30 faithful rows, with δ² in {1/2, 1/3, 1/4, 1/8}. |
| K16 | *L158–L171* *(private archive)* | Norm estimate: the distance from b_d/n^d to (z/q)·u_r is at most √(1 − z/q)·γ^d for d ≡ r mod z. | **VERIFIED** | [derived]; [computed] [`bounds`](../checks/fable_audit_w19_6p1_check.py#L2741-L2804) | The difference vanishes on Z and has modulus at most γ^d elsewhere; deleting the trivial coefficient is an orthogonal projection. Checked in exact rational arithmetic for d ≤ 24 on every nonlinear row of the nine groups. |
| K17 | *L173–L184* *(private archive)* | Inflation: the inflation of Ind_A^Q θ is the induction from the full preimage of A of the inflated θ, which stays linear and nontrivial although the preimage need not be abelian. Hence b_d lies in C_all(G) for every large d, also for reducible V; the zero and all-scalar cases are immediate. | **VERIFIED** | [derived]; [computed] [`criterion`](../checks/fable_audit_w19_6p1_check.py#L2927-L3025) | Correct. This is the step that repairs the original-group failure (§1.1 below). |
| K18 | *L188–L204* *(private archive)* | Sufficient condition (q/z)·√(1 − z/q)·γ^d < δ, with δ the least inradius over the slices, and D = max{1, 1 + ⌊log((q/z)√(1 − z/q)/δ) / (−log γ)⌋}. | **VERIFIED** | [derived]; [computed] [`bounds`](../checks/fable_audit_w19_6p1_check.py#L2741-L2804) | In all 30 faithful rows the cyclic entire-Hecke threshold is at most D(δ), by a margin of at most 5. |
| K19 | *L206–L210* *(private archive)* | Inradius estimate δ_r ≥ (q/z)^(−(k_r − 1)/2) from integral facet normals and Hadamard's inequality. | **VERIFIED** | [derived]; [computed] [`bounds`](../checks/fable_audit_w19_6p1_check.py#L2741-L2804) | A generator has squared norm equal to a count of double cosets, at most q/z; a facet normal is an integral cross product of k_r − 1 generators and pairs to a positive integer with u_r. Every exact δ_r² is at least (q/z)^(−(k_r − 1)). |
| K20 | *L212–L226* *(private archive)* | Coarse bound D = 1 + ⌊n²q²(k + 1)·log(q/z)/16⌋, from γ² ≤ 1 − 2(1 − cos(2π/q))/n² and −log γ ≥ 8/(n²q²); D = 1 when γ = 0 or q = z. | **VERIFIED** | [derived]; [computed] [`bounds`](../checks/fable_audit_w19_6p1_check.py#L2741-L2804) | Both inequalities were derived again (two distinct eigenvalues that are q-th roots of unity; 1 − cos x ≥ 2x²/π²). D(δ) ≤ D(Hadamard) ≤ D(coarse) in all 30 rows. |
| K21 | *L230* *(private archive)* | Outside inputs: Brauer meromorphy, Artin induction and inflation for the complete finite Euler products, entire continuation of nontrivial finite-order Hecke L-functions; the ramified factors are those of `ArtinHolomorphy.lean` lines 27, 34 and 40. | **VERIFIED** | [read] [`custody`](../checks/fable_audit_w19_6p1_check.py#L2042-L2084) | [`ArtinHolomorphy.lean` L27–L40](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L40) carry `inertiaInvariants`, `IsEulerFactor` and the determinant. The three theorems are classical and are declared as imports (List A item 1 of the response). |
| K22 | *L232–L252* *(private archive)* | With a rational decomposition and common denominator M, M times the order of the quotient at any s_0 equals a nonnegative combination of orders of entire Hecke L-functions. The quotient is single-valued meromorphic, hence entire, and no fractional power is taken. | **VERIFIED** | [derived] | Correct at every point, including zeros of ζ_K, s = 1 and ramified factors. Same argument as [benchmark L67](astra_w19_universal_analytic_tensor_stabilization.md#L67). |
| K23 | *L256* *(private archive)* | For faithful V with trivial scalar subgroup, cyclic subgroups suffice. | **VERIFIED** | [derived] | Then Z⟨g⟩ = ⟨g⟩. |
| K24 | *L258* *(private archive)* | In SL2(5) and in SL2(9) = 2.A6 the scalar centre of a faithful irreducible is {±I}, the involution is unique, ⟨−I, g⟩ is always cyclic, and noncyclic abelian subgroups are not needed. | **VERIFIED** | [computed] [`spin`](../checks/fable_audit_w19_6p1_check.py#L2296-L2354) | SL2(5): one involution and every ⟨Z, g⟩ cyclic. SL2(F9): 720 matrices, exactly one involution. The benchmark states the SL2(5) case ([benchmark L69](astra_w19_universal_analytic_tensor_stabilization.md#L69)). |
| K25 | *L260–L268* *(private archive)* | G = C2 × A5 and V = ε ⊗ V_3: faithful, scalar centre C2, value −1 at (1, t) for an involution t, and every odd power fails even centered cyclic membership. | **VERIFIED** | [derived]; [computed] [`c2a5`](../checks/fable_audit_w19_6p1_check.py#L2808-L2837) | The proof is correct: a nontrivial cyclic induction supported on the odd slice comes from a cyclic subgroup that contains the central C2, hence no conjugate of (1, t), and vanishes there; a centered trivial induction on that slice would need the index-two subgroup A5, which is not cyclic. The evaluation functional is nonnegative on M_cyc, not on M_ab, and pairs to −1 with every odd power up to d = 59. Thresholds 4, 4, 4, 5 in M_all, M_ab, C_all, C_ab; C_cyc fails at every d < 12. Not in the benchmark. |
| K26 | *L270–L272* *(private archive)* | In S5 odd powers of the sign are the sign and even reduced powers vanish; its original abelian and cyclic thresholds are infinite. | **VERIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259), [`criterion`](../checks/fable_audit_w19_6p1_check.py#L2927-L3025) | ∞ in M_ab, M_cyc, C_ab and C_cyc; 1 in M_all, C_all and U_all. Same example as [benchmark L53](astra_w19_universal_analytic_tensor_stabilization.md#L53). |
| K27 | *L273–L278* *(private archive)* | For V = 1 ⊕ sgn the reduced power is 2^(d−1)·sgn, which fails every original abelian and cyclic membership, while every reducible representation eventually lies in C_all. | **VERIFIED** | [computed] [`criterion`](../checks/fable_audit_w19_6p1_check.py#L2927-L3025) | (1 + sgn)^d = 2^(d−1)(1 + sgn) for d < 30. Same example as [benchmark L53](astra_w19_universal_analytic_tensor_stabilization.md#L53). |
| K28 | *L290–L293* *(private archive)* | A5 thresholds in (M_all, M_ab, M_cyc, C_all, C_ab, C_cyc): 3a and 3b: 4,4,4,4,6,6; 4: 1,2,2,2,2,2; 5: 1,2,2,1,2,2. | **VERIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259) | 24 numbers reproduced, each with a member certificate at the threshold, an integer Farkas functional one step below, and a tail certificate. |
| K29 | *L294–L299* *(private archive)* | S5 thresholds: sign 1,∞,∞,1,∞,∞; 4−: 2,4,4,2,5,5; 4+: 1,4,4,4,5,5; 5+: 2,2,2,2,2,2; 5−: 1,2,2,2,2,2; 6: 1,2,3,1,3,3. | **VERIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259) | 36 numbers reproduced. The response lists 4− before 4+; the benchmark lists 4+ first. |
| K30 | *L300–L307* *(private archive)* | SL2(5) thresholds: 2a and 2b: 12,12,12,12,17,17; 3a and 3b: 4,4,4,4,6,6; 4o: 1,2,2,2,2,2; 4s: 2,2,2,2,2,2; 5: 1,2,2,1,2,2; 6: 1,1,1,1,1,1. | **VERIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259), [`spin`](../checks/fable_audit_w19_6p1_check.py#L2296-L2354) | 48 numbers reproduced, including 12 and 17 for the spin doublets (§1.5 below). |
| K31 | *L308–L312* *(private archive)* | PSL2(7) thresholds: 3a and 3b: 4,6,6,6,7,7; 6: 1,2,3,2,4,4; 7: 1,2,2,1,2,2; 8: 1,2,2,1,2,2. | **VERIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259) | 30 numbers reproduced. |
| K32 | *L313–L318* *(private archive)* | A6 thresholds: 5a and 5b: 1,4,4,5,6,7; 8a and 8b: 3,3,3,3,4,4; 9: 1,2,2,2,2,2; 10: 1,2,3,3,3,3. | **VERIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259) | 36 numbers reproduced. A6 is the only group where C_ab and C_cyc differ (6 against 7 for the two quintets). |
| K33 | *L322–L325* *(private archive)* | The package checks exact Farkas failures and 19,143 nonnegative rational decompositions covering the successful powers through degree 114. | **VERIFIED** | [computed] [`counts`](../checks/fable_audit_w19_6p1_check.py#L2262-L2292) | 29 rows × 6 systems × 114 exponents = 19,836 cells, of which 693 fail, leaving 19,143. Each success is certified here by an exact LP below the tail cutoff and by the tail theorem above it. The package's own decompositions are not in custody. |
| K34 | *L326–L332* *(private archive)* | Constructive infinite-tail certificates start at most at 16, 15, 58, 13, 14 for the five groups; they use an explicit decomposition of each slice limit and an invertible generator basis and do not assume a complete facet list. | **QUALIFIED** | [computed] [`counts`](../checks/fable_audit_w19_6p1_check.py#L2262-L2292) (consistency only) | Numbers internal to a method whose files are not in custody. They are consistent: each is at least the largest finite threshold of its group (6, 5, 17, 7, 7) and at most 114. The audit's own tails start at 7, 7, 19, 7, 7 and certify the same thresholds. |
| K35 | *L334–L345* *(private archive)* | In A6, χ_10² = 1 + 2·5a + 2·5b + 2·8a + 2·8b + 3·9 + 2·10; the functional (−1,1,4,4,−7,1) is nonnegative on the safe cone and takes −3 on the reduced square; χ_10 is monomial; its safe threshold is 3. | **VERIFIED** | [computed] [`a6`](../checks/fable_audit_w19_6p1_check.py#L2357-L2370) | Exact. C_all fails for χ_10 at d = 2 only. Membership at d = 1 does not propagate. |
| K36 | *L353–L368* *(private archive)* | At s_0 ≠ 1 the vector of orders pairs nonnegatively with every linear induction, trivial ones included. On a cyclic subgroup the restricted Heilbronn character is a character of degree m = ord ζ_E, so its values have modulus at most m and the sum of squared orders is at most m². | **VERIFIED** | [derived] | Correct, and identical to [benchmark L149](astra_w19_universal_analytic_tensor_stabilization.md#L149). It makes the integer search finite. |
| K37 | *L371–L379* *(private archive)* | Sharp cutoffs m_max = 2, 2, 1, 2, 4 for A5, S5, SL2(5), PSL2(7), A6, with one formal witness each at m_max + 1. | **VERIFIED** | [computed] [`poles`](../checks/fable_audit_w19_6p1_check.py#L2382-L2406) | Exhaustive search over the integer ball on the degree hyperplane. All five witnesses satisfy every raw monomial inequality and have a negative coordinate; the S5 witness must be read in the response's own row order. Numbers of witnesses at m_max + 1: 1, 2, 4, 1, 10. |
| K38 | *L381* *(private archive)* | Each lower bound is certified by rational Farkas identities and exact integer exclusion, and the report contains a paper proof of the A6 bound 4. | **QUALIFIED** | not in custody | The bounds themselves are verified (K37). The Farkas identities and the paper proof belong to the package. |
| K39 | *L383–L391* *(private archive)* | For A6-extensions, ord ζ_E ≤ 4 at s_0 excludes every Artin pole at s_0. Sharpness refers to the necessary order constraints only. The exclusion s_0 ≠ 1 is needed. | **VERIFIED** | [computed] [`poles`](../checks/fable_audit_w19_6p1_check.py#L2382-L2406); [derived] | No integer order vector with m ≤ 4 has a negative coordinate. The trivial Artin factor has a pole at 1. |
| K40 | *L395–L401* *(private archive)* | For 0 < s < 1, η(s) > 0 and therefore ζ_Q(s) < 0. | **VERIFIED** | [derived] | Pair consecutive terms of the alternating series; 1 − 2^(1−s) < 0. |
| K41 | *L403–L417* *(private archive)* | Over Q every centered generator has a holomorphic L-function on (0,1). The additional non-monomial irreducibles are A5: 4; S5: 4+ and 5−; SL2(5): 4o; PSL2(7): 6; A6: 5a, 5b and 9, each from an identity Ind_H 1 = 1 + χ with H = A4; S4 and C5:C4; SL2(3); the Fano stabiliser S4; the two classes of A5 and a subgroup of order 36. | **VERIFIED** | [computed] [`realaxis`](../checks/fable_audit_w19_6p1_check.py#L2445-L2490) | The centred-only axes are exactly these, with multiplicity one and stabilisers of orders 12; 24 and 20; 24; 24; 60, 60 and 36, of the stated isomorphism types (element-order histograms). Same list as [benchmark L166–L172](astra_w19_universal_analytic_tensor_stabilization.md#L166-L172). |
| K42 | *L419* *(private archive)* | The list is exact for the centered-cone mechanism; no exhaustive classification by other analytic methods is claimed. | **VERIFIED** | [computed] [`realaxis`](../checks/fable_audit_w19_6p1_check.py#L2445-L2490) | In these five groups the benchmark's wider pair mechanism adds nothing, and every other non-monomial irreducible has a valid order vector that is negative on it. |
| K43 | *L423–L443* *(private archive)* | For every finite group, with T the cone of all reduced pure powers χ^d, d ≥ 2: C_all + T is the full orthant only if C_all is, and M_all + T is the full orthant only if M_all is. | **VERIFIED** | [derived] §2 below; [computed] [`pure`](../checks/fable_audit_w19_6p1_check.py#L2544-L2580), [`sweep`](../checks/fable_audit_w19_6p1_check.py#L3057-L3100) | Proof correct. This answers a question the benchmark leaves open ([benchmark L265](astra_w19_universal_analytic_tensor_stabilization.md#L265)). |
| K44 | *L447–L471* *(private archive)* | Part A: if χ^d = a·1 + b·ψ with b > 0 and some Ind_H θ equals t·χ, then ψ is quasi-monomial. | **VERIFIED** | [derived]; [computed] [`pure`](../checks/fable_audit_w19_6p1_check.py#L2544-L2580), [`sweep`](../checks/fable_audit_w19_6p1_check.py#L3057-L3100) | The diagonal orbit gives Ind_H θ^d. If θ^d = 1 then Ind_H 1 = 1 + kψ, Mackey counts t² double cosets with trivial stabiliser character among 1 + k², and t² = 1 + k² is impossible, so some orbit induces a multiple of ψ from a nontrivial character. |
| K45 | *L473–L498* *(private archive)* | Part B: if χ^d = a·1 + b·ψ with ψ not quasi-monomial, then ψ(1) > χ(1). | **VERIFIED** | [derived]; [computed] [`pure`](../checks/fable_audit_w19_6p1_check.py#L2544-L2580), [`sweep`](../checks/fable_audit_w19_6p1_check.py#L3057-L3100) | Both cases derived again: for a = 0 the norm bound b ≤ n^(d−1) with equality only for a character vanishing off its scalar subgroup; for a > 0 the inequality n²(c² + 1) ≤ (c + m)² and the exclusion of n = 2. |
| K46 | *L500* *(private archive)* | A nonlinear irreducible character vanishes somewhere, by averaging squared moduli over Galois conjugates with AM–GM. | **VERIFIED** | [derived] | Burnside's theorem. The sketch is the classical proof and is complete as stated. The report said to contain it is not in custody and is not needed. |
| K47 | *L502–L524* *(private archive)* | Part C: an axis of M_all that is not quasi-monomial is an irreducible deleted transitive permutation character with multiplicity t = 1; such a χ occurs in χ², and every reduced higher power keeps at least two distinct nontrivial constituents. | **VERIFIED** | [derived]; [computed] [`pure`](../checks/fable_audit_w19_6p1_check.py#L2544-L2580), [`sweep`](../checks/fable_audit_w19_6p1_check.py#L3057-L3100) | Integrality and zero average force t = 1; the projected coordinatewise product is a nonzero map U ⊗ U → U; n² = 1 + kn is impossible. In all 13 groups each such character is rational-valued and its square has trivial multiplicity one and at least two nontrivial constituents. |
| K48 | *L526–L530* *(private archive)* | Part D: a missing axis of least degree cannot be isolated, which proves both statements of K43. | **VERIFIED** | [derived] | By nonnegativity of all coordinates an isolating combination needs one power supported on that axis alone; Part B puts its base in the original cone, and Parts A and C exclude both kinds of base. |
| K49 | *L534–L546* *(private archive)* | Five centered witnesses, nonnegative on M_all and on every reduced pure power, each with a negative coordinate: A5 (1,−1,0,1); S5 (1,−1,0,0,0,1); SL2(5) (−1,−1,0,0,0,2,0,0); PSL2(7) (0,−1,1,1,0); A6 (0,1,1,−1,0,0). | **VERIFIED** | [computed] [`pure`](../checks/fable_audit_w19_6p1_check.py#L2544-L2580) | Each is nonnegative on every centered generator and on all 34 exceptional powers; the remaining powers lie in M_all. Also tested directly for 2 ≤ d ≤ 39. Negative coordinates at A5: 3b; S5: 4−; SL2(5): 2a, 2b; PSL2(7): 3b; A6: 8b. |
| K50 | *L548–L551* *(private archive)* | C_all is the full orthant exactly when every irreducible is quasi-monomial; M_all is full exactly when every nontrivial irreducible is quasi-monomial or an irreducible deleted transitive permutation character. | **VERIFIED** | [derived]; [computed] [`sweep`](../checks/fable_audit_w19_6p1_check.py#L3057-L3100) | Immediate from nonnegativity of the generators and Part C. Checked as set identities on 13 groups. |
| K51 | *L553* *(private archive)* | These conditions are not identified with monomiality; the distinction is explicit in the cited literature. | **VERIFIED** | [read] source; [computed] [`realaxis`](../checks/fable_audit_w19_6p1_check.py#L2445-L2490) | Cimpoeaş and Radu, Czechoslovak Math. J. 72 (2022), 1065–1079 ([dml.cz 151130](https://dml.cz/handle/10338.dmlcz/151130)), define quasi-monomial characters and state that it is not known whether a quasi-monomial group can fail to be monomial. In the nine groups the two notions coincide on every irreducible. |
| K52 | *L557–L563* *(private archive)* | With a nontrivial linear λ the product (ψ ⊗ λ^(−1)) ⊗ λ = ψ closes the cone formally; S5 with its sign is a non-monomial example; no new holomorphy follows. | **VERIFIED** | [derived]; [computed] [`augmented`](../checks/fable_audit_w19_6p1_check.py#L2591-L2659) | With nontrivial linear factors the missing axes of S5 and of SL2(3) close, through 2 and 3 necessary twisted generators. Same as [benchmark L204](astra_w19_universal_analytic_tensor_stabilization.md#L204). |
| K53 | *L565–L570* *(private archive)* | For the spin doublet V_2 of SL2(5): Sym² V_2 = χ_3 and Sym³ V_2 = χ_4s, both irreducible; no symmetric-power holomorphy theorem is claimed. | **VERIFIED** | [computed] [`augmented`](../checks/fable_audit_w19_6p1_check.py#L2591-L2659) | Sym²(2a) = 3b and Sym³(2a) = 4s in the audit's labelling. |
| K54 | *L578–L587* *(private archive)* | Faithful doublets: threshold 1 for Q8, 2 for each of the three doublets of SL2(3), 1 for C3⋊C4 and 1 for S3, the same in all six cones. | **VERIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259) | 36 numbers reproduced; the same values hold in U_all. Same as [benchmark L219](astra_w19_universal_analytic_tensor_stabilization.md#L219). |
| K55 | *L589–L608* *(private archive)* | Q8: χ^(2k) = 4^(k−1)(1 + λ1 + λ2 + λ3) and χ^(2k+1) = 4^k·χ; χ is induced from C4, and λ1 + λ2 + λ3 is half the sum of the three inductions of the quadratic character of C4. | **VERIFIED** | [computed] [`local`](../checks/fable_audit_w19_6p1_check.py#L2679-L2737) | Formulas checked to d = 31. The inductions from the three C4 are χ and the three pair sums. |
| K56 | *L610–L650* *(private archive)* | SL2(3): the six cyclic inductions, the closed formulas for even and odd powers of χ_0 with nonnegative decompositions, and failure at d = 1. | **VERIFIED** | [computed] [`local`](../checks/fable_audit_w19_6p1_check.py#L2679-L2737), [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259); [derived] | Formulas checked to d = 31; the last coefficient is Q − P/2 = (4^k − 4)/6 ≥ 0. At d = 1 an integer Farkas functional separates each doublet. |
| K57 | *L652* *(private archive)* | The report gives analogous all-exponent decompositions for S3 and C3⋊C4. | **QUALIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259) (thresholds only) | The decompositions belong to the package. The two thresholds are certified independently. For S3 one closed form is χ^d = a_d(1 + s) + b_d·χ with b_d ≥ a_d, hence a_d(s + χ) + (b_d − a_d)χ. |
| K58 | *L656–L662* *(private archive)* | Against the stipulated geometric thresholds: Q8 gives 1 against 6, and SL2(3) with wild Q8 gives 2 against 6. | **VERIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259); [read] [`records`](../checks/fable_audit_w19_6p1_check.py#L2126-L2146) | Analytic values exact. The [dyadic record L5–L11](../wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md#L5-L11) states that six is the least stabilization dimension exactly for quaternion wild inertia, which covers both rows. |
| K59 | *L663* *(private archive)* | C3⋊C4 with wild C3 gives 1 against the geometric 4. | **QUALIFIED** | [computed] [`thresholds`](../checks/fable_audit_w19_6p1_check.py#L2203-L2259); [read] [`records`](../checks/fable_audit_w19_6p1_check.py#L2126-L2146) | The analytic value is exact. The 4 is the prompt's uniform value for wild p = 3 ([prompt L65](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md#L65)). The pinned record proves that four factors suffice at 3 and that two named curves need four ([L109](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L109), [L259](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L259)); it does not attribute 4 to this inertia type. The refutation of equality rests on the Q8 row alone. |
| K60 | *L668–L670* *(private archive)* | Wild inertia is a p-group: Q8 inside SL2(3), C3 inside C3⋊C4. | **VERIFIED** | [derived]; [computed] [`groups`](../checks/fable_audit_w19_6p1_check.py#L2164-L2196) | These are the normal Sylow subgroups; they are the derived subgroups, of orders 8 and 3. |
| K61 | *L671* *(private archive)* | S3 is not a faithful finite elliptic inertia image on H¹ for ℓ ≠ p: inertia has trivial determinant, the standard doublet of S3 has determinant sign. | **VERIFIED** | [computed] [`local`](../checks/fable_audit_w19_6p1_check.py#L2679-L2737); [derived] | The S3 doublet has determinant sign; the doublets of Q8, SL2(3) (2o) and Dic3 (2f) have trivial determinant. The determinant constraint is the Weil pairing; the cited Darmon–Diamond–Taylor text was not opened. This corrects the prompt, which lists S3 over Q_3 ([prompt L64](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md#L64)). The benchmark computes S3 without this remark. |
| K62 | *L675–L684* *(private archive)* | For a given lower ramification filtration, Sw(V^⊗d) is the sum over i ≥ 1 of (order of G_i / order of G_0) times (n^d minus the dimension of G_i-invariants); it depends on the filtration. | **VERIFIED** | [derived]; [computed] [`local`](../checks/fable_audit_w19_6p1_check.py#L2679-L2737), [`mutations`](../checks/fable_audit_w19_6p1_check.py#L3134-L3260) | The averaged character sum is the dimension of invariants. Shortening the filtration changes the value (corruption control). |
| K63 | *L686–L711* *(private archive)* | E_0: y² + y = x³ has good reduction at 2 (discriminant −27); E: y² = x³ + 2 is its quadratic twist by 2; inertia acts by ε ⊕ ε; Q_2(√2) has G_0 = G_1 = G_2 = C2 and G_3 = 1, so Sw(ε) = 2; Sw(V^⊗d) is 2^(d+1) for odd d and 0 for even d. | **VERIFIED** | [computed] [`local`](../checks/fable_audit_w19_6p1_check.py#L2679-L2737); [derived] | Discriminant −27; x³ + 16·2³ = x³ + 2·2⁶ is the twist of the completed-square model x³ + 16; the different exponent 3 gives the filtration and Sw(ε) = 2. Normalized sequence 2, 0, 2, 0, … for d ≤ 12 and by the formula for all d. |
| K64 | *L715–L723* *(private archive)* | Künneth gives H¹(A)^⊗d inside H^d(A^d) but does not identify the top-form lattices with the character-cone data; multiplicative reduction keeps infinite unipotent inertia; the proposed duality and Swan mechanism are refuted, and refined motivic relations are not excluded. | **VERIFIED** | [derived] | Statement of scope, consistent with K58, K63 and with [benchmark L223–L228](astra_w19_universal_analytic_tensor_stabilization.md#L223-L228). |
| K65 | *L731* *(private archive)* | The theorem gives the entire-extension property of `ArtinHolomorphy.lean` lines 42 and 51 for high reduced tensor powers and does not remove the irreducible d = 1 quantifier. | **VERIFIED** | [read] [`custody`](../checks/fable_audit_w19_6p1_check.py#L2042-L2084) | [`ArtinHolomorphy.lean` L42–L51](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L51): line 42 is `def ArtinConjecture : Prop`, line 51 the `HasProd` clause. The archived predicate quantifies over irreducible nontrivial ρ (lines 46–47). A reduced tensor power is a different, generally reducible, representation, so no instance of the predicate is claimed, and the response says so. |
| K66 | *L733–L750* *(private archive)* | For any extension F/K with Galois closure E and P = Ind_H 1: P^⊗d is the permutation representation on (G/H)^d, its L-function is the product over orbits of ζ of the fixed field of a stabiliser, and that product divided by ζ_K to the number of orbits is entire for every large d. | **VERIFIED** | [derived]; [computed] [`dedekind`](../checks/fable_audit_w19_6p1_check.py#L3029-L3053) | For d = 2 the orbit count equals the norm of the permutation character for every subgroup, up to conjugacy, of eight groups. Same family as [benchmark L234](astra_w19_universal_analytic_tensor_stabilization.md#L234). |
| K67 | *L752–L761* *(private archive)* | W = Ind_{H∩J} 1 + Ind_{⟨H,J⟩} 1 − Ind_H 1 − Ind_J 1 is a genuine character orthogonal to 1, and its L-function is the compositum quotient of `DedekindConjecture.lean` lines 15 and 20. The theorem applies to its reduced high tensor powers, not to d = 1. | **VERIFIED** | [computed] [`dedekind`](../checks/fable_audit_w19_6p1_check.py#L3029-L3053); [read] [`custody`](../checks/fable_audit_w19_6p1_check.py#L2042-L2084) | Genuine and orthogonal to 1 on all 7,305 pairs (H, J) of eight groups, H a class representative and J any subgroup; in general the multiplicity is dim V^(H∩J) − dim(V^H + V^J) ≥ 0. [`DedekindConjecture.lean` L15–L20](../../statements_only/statements_only/DedekindConjecture.lean#L15-L20). Same character as the benchmark's Θ ([benchmark L234–L238](astra_w19_universal_analytic_tensor_stabilization.md#L234-L238)). |
| K68 | *L765–L767* *(private archive)* | The remaining barrier: pure tensor powers cannot fill a proper safe or centered cone; ERH needs the location of zeros (`ExtendedRiemannHypothesis.lean` lines 8 and 12), which entire continuation does not give. | **VERIFIED** | [read] [`custody`](../checks/fable_audit_w19_6p1_check.py#L2042-L2084); K43 | [`ExtendedRiemannHypothesis.lean` L8–L12](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12): `def Statement : Prop` and the clause that a zero has real part 1/2. |
| K69 | *L769–L773* *(private archive)* | The stipulated product identity J_{m,d} = J_m^d preserves the normalized logarithmic loss. | **QUALIFIED** | [read] [`records`](../checks/fable_audit_w19_6p1_check.py#L2126-L2146) | Stipulated in the prompt ([prompt L15](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md#L15)) and not recomputed here. The pinned record proves equality for complex coefficients at every m and for real coefficients at m = 3 and m = 4; otherwise it proves two-sided bounds ([L211–L219](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L211-L219)). Nothing else in the response depends on it. |
| K70 | *L777–L789* *(private archive)* | Gate C table of seven proved claims against six anchors: no arrow to ABC, no Axiom D arrow, no ERH arrow; the Artin and Dedekind entries are tensor-family theorems and exact benchmarks; the geometric entry is the refuted equality. | **VERIFIED** | [read] [`gatec`](../checks/fable_audit_w19_6p1_check.py#L3104-L3116) | §4 below. No anchor is inflated. |
| K71 | *L787* *(private archive)* | Geometric interfaces: `HeightConjecture.lean` lines 17, 35, 153, 162, 189, 199, 279, 297 and `BogomolovMiyaokaYau.lean` lines 162, 167, 201, 209. The archive defines no anchor named Axiom D. | **VERIFIED** | [read] [`custody`](../checks/fable_audit_w19_6p1_check.py#L2042-L2084), [`records`](../checks/fable_audit_w19_6p1_check.py#L2126-L2146) | All twelve cited lines carry the definitions or clauses in question. None of the 41 archive members is named for Axiom D; the canonical register sources that anchor to a Wave 1 record. The BMY file is not one of the four files of the canonical GEOM anchor ([register L13–L23](../../STRENGTH_LEDGER.md#L13-L23)); no arrow is drawn from it. |
| K72 | *L795–L806* *(private archive)* | List A items 1–12: outside theorems, cone convention, faithful image, topology, pole sharpness, real-axis completeness, terminology, mixed and symmetric powers, geometric premise, local inputs, scope of the bridge and of the architecture. | **VERIFIED** | [read] | Each restates a limit adjudicated above: K21, K07, K17 and K26, K10, K39, K42, K51, K52–K53, K58–K59, K61 and K63, K64, K70. Item 9 is accurate: the geometric thresholds are stipulated input. |
| K73 | *L807* *(private archive)* | List A item 13: ten discovery or integration incidents are recorded; the exploratory total was not tracked. | **QUALIFIED** | not in custody | A statement about the working process and about a file of the package. |
| K74 | *L843–L844* *(private archive)* | Exact verification of 19,143 rational decompositions, of 149 centered generators and of 34 exceptional centered powers. | **VERIFIED** | [computed] [`counts`](../checks/fable_audit_w19_6p1_check.py#L2262-L2292) | 149 = 15+41+30+22+41 distinct nonzero centered columns; 34 = 4+0+24+4+2 pairs (χ, d ≥ 2) outside M_all; 19,143 as in K33. The exact agreement of three counts is independent evidence that the package computed what the response reports. |
| K75 | *L838–L842* *(private archive)*, *L845–L861* *(private archive)* | The final archive passed two deterministic builds, two fresh-extraction replays, identical normal and optimized logs, eight corruption controls, a rehash and a manifest check; detached records are listed; final gate PASS. | **QUALIFIED** | not in custody | Statements about files and runs that this audit cannot inspect. The audit's own verifier rejects 17 corruptions of its inputs and certificates. |

**Totals.** 75 claims: 67 VERIFIED, 8 QUALIFIED (K06, K34, K38, K57, K59, K69, K73, K75), 0 REFUTED. List B of the response (*L811–L832* *(private archive)*) restates K12, K16, K18–K20, K22, K28–K32 with K35, K37, K43–K48, K49, K54, K63 and K67, and adds no claim.

## 4. Gate C Strength Ledger: six anchors

[read] The anchors and their benchmark sub-targets are those of the [canonical register, lines 13–23](../../STRENGTH_LEDGER.md#L13-L23). The response's own table has seven claims by six anchors (*L777–L785* *(private archive)*); the benchmark has one row per anchor ([benchmark L240–L247](astra_w19_universal_analytic_tensor_stabilization.md#L240-L247)). [`gatec`](../checks/fable_audit_w19_6p1_check.py#L3104-L3116), [`records`](../checks/fable_audit_w19_6p1_check.py#L2126-L2146)

| Anchor and canonical source | Arrow claimed by W19-6P1 | Arrow claimed by `a2dfcc8` | What the audit confirms | Inflation |
|---|---|---|---|---|
| **ABC** · `AbcInequalityRationals.lean` | None: “No arrow proved”, and “No new height bound” for the product identity | None to the tower bound or to ABC-QUAL-FREY | No arrow. A finite character cone carries no height or discriminant information. | None |
| **Axiom D** · Wave 1 record, not an archive file | None: “No supplied definition” in every row | None to AXD-DYADIC | No arrow. The response's remark is accurate: none of the 41 archive members is named for Axiom D. | None |
| **ERH** · [`ExtendedRiemannHypothesis.lean` L8–L12](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12) | None: “No zero-location arrow” | Narrow class obstruction: the full orthant still allows positive orders off the line; ERH-F12-SIZE open | No arrow. Entire continuation controls poles, not zeros. The benchmark's remark describes the limit of the method and claims nothing about ERH. | None |
| **Artin** · [`ArtinHolomorphy.lean` L42–L51](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L51) | Universal tensor-family theorem; exact benchmarks; pointwise pole exclusion; (0,1) holomorphy; isolation obstruction; exact local character results | Unconditional high-power entirety for all groups and the real subcases; ARTIN-A5-PAIR at degree one open | Unconditional theorem (ZFC ⇒) for the reduced tensor powers of every representation, from an explicit D on. It supplies no instance of the archived predicate, which quantifies over irreducible nontrivial ρ, and both documents say that d = 1 stays open. The pure-power theorem is a class obstruction for a named natural class. | None |
| **Dedekind** · [`DedekindConjecture.lean` L10–L20](../../statements_only/statements_only/DedekindConjecture.lean#L10-L20) | Universal tensorized families; centered quotients kept apart; explicit relative quotients | Unconditional Galois Quotient, tensorized Quotient and Compositum families, real DED-A5-RHO4 over Q; degree one open | Unconditional theorems for the orbit products of K66 and for the tensor powers of the compositum character of K67. The degree-one quotient of a non-normal extension is exactly the generator that separates M from C; for A5 it is holomorphic on (0,1) over Q and open elsewhere. | None |
| **GEOM** · `HeightConjecture.lean`, `LangSilvermanConjecture.lean`, `ZilberPinkConjecture.lean`, `ZilberPinkHeights.lean` | “Threshold equality refuted”; no lattice identification; the stipulated loss persists | Narrow obstruction to equality of thresholds and to Swan stabilization; GEOM-INTERFACE untouched | One proposed identification is refuted: 1 ≠ 6 for Q8, and the normalized Swan conductor oscillates. GEOM-INTERFACE is untouched. The response cites interface lines in `HeightConjecture.lean` and in `BogomolovMiyaokaYau.lean`; the latter is outside the canonical GEOM sources, and no arrow is drawn from either. | None |

**Result.** Zero anchor inflation in both documents. Under the Gate C rules the credit is for unconditional sub-theorems on the Artin and Dedekind side and for one class obstruction; no anchor or benchmark sub-target is claimed, and no reformulation is presented as progress.

## 5. List A: technical uncertainties, qualified and discrepant items

1. **Package not in custody.** The 64-file certificate of W19-6P1, its Farkas identities, its paper proof for A6, its decompositions for S3 and C3⋊C4 and its incident log could not be inspected (K06, K38, K57, K73, K75). No verdict above relies on them.
2. **Tail starts 16, 15, 58, 13, 14 (K34).** Not reproducible without the package. They are consistent with every threshold, and the audit closes the same tails from 7, 7, 19, 7, 7 by a different certificate.
3. **Triadic geometric entry (K59).** The value 4 for C3⋊C4 is the prompt's uniform value at p = 3. The pinned record shows that 4 is sharp at 3 on two curves and does not classify by inertia type. The refutation of equality stands on Q8.
4. **Product identity (K69).** Stipulated by the prompt and used by the response only as an analogy. The pinned record proves it for complex coefficients, and for real coefficients at m = 3 and 4.
5. **The benchmark's original-group criterion is tested, not proved again.** 1,286 exact tests in the window 46 ≤ d ≤ 60 reach all nine of its rows (D = G: 786; Z outside the family: 95; scalar: 88; t = 1: 110; t = 2, no admissible quadratic character: 41; t = 2, quadratic cone: 48; t = 2, square not a positive constant: 56; t > 2: 24; vanishes on X: 38). A finite window cannot prove a statement about all large d; the proof in the benchmark was read and no gap was found.
6. **Windows and proofs.** The thresholds of the nine groups hold for all d by tail certificates. The thresholds of C2 × A5 use the analytic tail from d = 12. The universal theorem on 643 representations and the pure-power witnesses up to d = 39 are window checks that accompany hand proofs.
7. **Order and label traps.** W19-6P1 lists the S5 rows as sign, 4−, 4+, 5+, 5−, 6 and the benchmark as s, 4+, 4−, 5+, 5−, 6. Vectors of one document read in the order of the other fail (two corruption controls). Galois-conjugate partners such as 3a and 3b are fixed only up to exchange; the verifier tests every admissible exchange.
8. **Outside theorems.** Brauer induction, Artin formalism at ramified primes and Hecke's theorem are imported by both documents. The audit opened two cited sources (K13, K51). It did not open Darmon–Diamond–Taylor (K61) or the tetrahedral references of the benchmark.
9. **Realization of the benchmark's Q8 filtration.** The Swan values follow from the stated filtration. That it occurs for an actual extension is the benchmark's citation.
10. **Geometric interface citation.** The response's interface lines include `BogomolovMiyaokaYau.lean`, which is not among the four files of the canonical GEOM anchor (K71). The cited lines exist and carry no arrow.
11. **Dedekind stage.** The compositum character is tested on eight groups; A6 is left out for running time. The general statement follows from the dimension formula (K67).
12. **Limits of independence.** The verifier shares no code and no group model with the benchmark's, and the tails of the nine-group table use a different certificate. For C2 × A5, A5 × S3, GL2(3), SL2(8) and PSL2(11) it uses the dual estimate that the benchmark also uses. Both read the definition of the cones from the same prompt, and the labels follow the benchmark.
13. **Corrections to the prompt made by the documents.** The A5 sanity check 4, 4, 2, 1 is wrong for the projected cone at χ_4 (both); the abelian slice argument fails in the original group (both); S3 is not an elliptic inertia group (W19-6P1 only).
14. **Statements about a method.** The pole cutoffs and the real-interval lists delimit what the monomial inequalities imply. No witness is an actual pole, and both documents say so.
15. **Moving HEAD.** HEAD advanced 8 commits during the audit. The pinned inputs are unchanged. The stage `records` checks the quoted lines of four files outside the pins and tolerates later edits as long as the quoted text survives.

## 6. List B: high-impact cross-family certified results

1. [derived] [computed] **Universal stabilization.** For every finite Galois extension and every finite-dimensional representation V, the reduced tensor powers of V have entire L-functions from an explicit exponent on. Two independent proofs (W19-6P1 and the benchmark), a third reading here, and exact confirmation on 643 representations of 15 groups. K01, K14–K17, K22.
2. [derived] [computed] **Interior of the nontrivial cyclic cone.** reg − 1 is strictly interior to the cone of inductions of nontrivial cyclic characters, for every finite group; for a Galois extension this gives ζ_E/ζ_K entire. K12.
3. [computed] **Two cones.** The projected cone and the entire-Hecke cone differ already for A5: 4,4,1,1 against 4,4,2,1. The difference is the open quintic Dedekind quotient. K07, K09.
4. [computed] **Nine groups, seven systems.** 63 cells and 322 exact thresholds, with a certificate at each boundary and for each infinite tail; 210 of them stated by both documents. K28–K32, K54.
5. [computed] **Spin doublets.** Threshold 12 in the full cones and 17 in the cyclic and abelian entire-Hecke cones, with the integer functional of value −23 at d = 11. §1.5.
6. [computed] **Pole cutoffs.** 2, 2, 1, 2, 4 for A5, S5, SL2(5), PSL2(7), A6; none for the monomial groups Q8, Dic3, S3; 1 for SL2(3). K37, K39.
7. [computed] **Real interval.** Over Q the non-monomial irreducibles 4 (A5); 4+, 5− (S5); 4o (SL2(5)); 6 (PSL2(7)); 5a, 5b, 9 (A6) and the pair 2a, 2b (SL2(3)) are holomorphic on (0,1), and no other is reached by the monomial inequalities. K41, K42.
8. [derived] [computed] **Pure powers never close a proper cone.** W19-6P1's theorem, for both cones and every finite group, with the exact description of the axes by quasi-monomial and deleted permutation characters. New relative to the benchmark. K43–K50, §2.
9. [derived] [computed] **Which subgroups are needed.** Cyclic subgroups suffice for SL2(5) and SL2(9). They do not suffice for ε ⊗ V_3 on C2 × A5 (W19-6P1). In the original group the abelian slice can vanish, with an exact criterion (benchmark). K24, K25, §1.1.
10. [derived] [computed] **Explicit bounds.** (N² − 1)γ^d ≤ 1 (benchmark) and the inradius bound with its two closed forms (W19-6P1), all valid on 30 rows. K18–K20, §1.4.
11. [computed] [read] **No threshold duality.** Q8 has analytic threshold 1 and geometric threshold 6, and normalized Swan conductors oscillate in two explicit examples. K58, K62, K63.
12. [derived] [computed] **Tensorized Dedekind families.** The orbit products for powers of a permutation character and the tensor powers of the compositum character are entire from an explicit exponent on. K66, K67.
13. [computed] **Symmetric powers and tensor words.** The benchmark's exact counts of necessary generators, and the survival of 3a, 3b (A5), 4−, 5+ (S5), 2a, 2b (SL2(5)), 3a, 3b (PSL2(7)), 8a, 8b (A6) under both families. §1.7.
14. [computed] **Membership does not propagate.** In A6 the monomial χ_10 is in the entire-Hecke cone at d = 1 and outside it at d = 2. K35.

## 7. The independent verifier

[computed] `attacks/checks/fable_audit_w19_6p1_check.py` (143,131 B, SHA-256 `56ba5bf5aeb998cbcab2fb405a59e1cf9660f16e61efcf7a013c556ef35e5087`) is one self-contained file. It builds each group as a Cayley table from a concrete model that differs from the benchmark's: A5 as SL2(F4), S5 as PGL2(F5), SL2(5) as the icosian units, PSL2(7) as GL3(F2), A6 as PSL2(F9), Q8 and SL2(3) as Lipschitz and Hurwitz units. It enumerates every subgroup and every linear character of every subgroup, computes inductions in the cyclotomic integers of the exponent, finds the irreducibles by lattice reduction of the monomial characters and checks orthonormality exactly. Membership is decided by a rational simplex whose answer is always checked again: a nonnegative rational decomposition, or an integer Farkas functional. Infinite tails of the nine-group table are closed by the exact inradius of the slice cone, from its complete facet list; the additional groups use an analytic dual estimate. The claims of both documents are parsed from the pinned bytes and compared entry by entry.

```text
[PASS] custody    4 pinned inputs, 41 archive members, 26 cited source lines, 5 extracted copies identical, 38 + 23 claim fragments, 29 + 63 table rows parsed (101 checks)
[PASS] records    20 quoted lines in 4 records outside the pins: 4 files unchanged, 0 edited since the audit (9 checks)
[PASS] groups     10 models built and identified; subgroup totals [59, 156, 76, 179, 501, 6, 15, 8, 6]; cyclotomic polynomials for e in [4, 6, 12, 30, 60, 84] agree with SymPy (63 checks)
[PASS] thresholds 63 benchmark cells (322 numbers) and 210 response numbers reproduced; 185 Farkas boundaries; 1119 exact LPs (619 checks)
[PASS] counts     19,143 = 19,836 - 693 reproduced; 149 = 15+41+30+22+41; 34 = 4+0+24+4+2; own tail starts [7, 7, 19, 7, 7] (173 checks)
[PASS] spin       d=11 dual pairs to -23; d=12 and d=13 certificates exact; failures 1..11 (full) and 1..12,14,16 (cyclic Hecke) (22 checks)
[PASS] a6         chi_10^2 = 1+2(5a+5b+8a+8b)+3*9+2*10; functional value -3; C_all fails exactly at d = 2 (8 checks)
[PASS] poles      m_max = A5 2, S5 2, 2.A5 1, PSL2(7) 2, A6 4, Q8 inf, SL2(3) 1, Dic3 inf, S3 inf; all quoted witnesses valid (42 checks)
[PASS] realaxis   centred-only axes A5 {4}; S5 {4+,5-}; 2.A5 {4o}; PSL2(7) {6}; A6 {5a,5b,9}; benchmark adds SL2(3) {2a,2b} (76 checks)
[PASS] pure       benchmark table of necessary powers and missing axes reproduced; 5 response witnesses valid on M_all and on all 34 exceptional powers (245 checks)
[PASS] augmented  benchmark 4 x 9 count table reproduced; axes after symmetric powers and nonlinear words: A5 {3a,3b}; S5 {4-,5+}; 2.A5 {2a,2b}; PSL2(7) {3a,3b}; A6 {8a,8b} (57 checks)
[PASS] local      Q8 and SL2(3) closed formulas to d = 31; determinants: S3 doublet sign, Q8/2o/2f trivial; Swan 2,0,2,0,... and 3/2,3/4,... (77 checks)
[PASS] bounds     30 faithful nonlinear rows: threshold <= D(delta) <= D(Hadamard) <= D(coarse) and <= benchmark bound; 2a: 17 <= 22 <= 49 <= 73699, benchmark 39 (1974 checks)
[PASS] c2a5       eps x V3: every odd power pairs to -1 against a functional valid on M_cyc; thresholds 4,4,4,5,4 in M_all,M_ab,C_all,C_ab,U_all (75 checks)
[PASS] criterion  287 + 356 representations, all in C_all for 46 <= d <= 60; 574 + 712 family tests agree with the benchmark criterion, all 9 of its rows exercised; A5 x S3 and GL2(3) doublets never enter M_ab (1975 checks)
[PASS] dedekind   compositum character genuine and orthogonal to 1 on 7305 subgroup pairs; rank identity checked (7383 checks)
[PASS] sweep      13 groups (orders up to 660): in all 10 with a proper centred cone the pure powers leave it proper; parts A, B, C hold on every single-axis power (315 checks)
[PASS] gatec      response ledger: 7 rows x 6 anchors; ABC, Axiom D and ERH columns claim no arrow; d = 1 disclaimers present (8 checks)
[PASS] mutations  17 corruption controls rejected (18 checks)
SELFTEST PASS: 19 stages, 13240 checks, 17 corruption controls rejected
```

The 17 corruption controls, each of which must be rejected:

1. One flipped bit in the response fails the SHA-256 pin.
2. One changed digit in the response table is located.
3. The Hecke value 4,4,2,1 written into the projected A5 cell is located.
4. The two cone conventions are told apart (A5, chi_4 at d = 1).
5. A reversed Farkas functional is rejected.
6. A Farkas functional with one entry changed is rejected.
7. Threshold 11 instead of 12 for the spin doublet is rejected.
8. A rescaled decomposition coefficient is rejected.
9. One altered character value breaks orthonormality.
10. Two swapped products in a Cayley table are rejected.
11. An order vector with a negative trivial coordinate is rejected.
12. The response's S5 pole witness read in the benchmark's order is rejected.
13. The response's S5 pure-power witness read in the benchmark's order is rejected.
14. The tail inequality fails one step before each cutoff.
15. A shortened ramification filtration changes the Swan sum.
16. A line citation shifted by one misses the declaration.
17. Quoted record lines shifted by one are rejected.

## 8. Reproduction

```sh
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w19_6p1_check.py --selftest
```

Expected: exit status 0 and the final line `SELFTEST PASS: 19 stages, 13240 checks, 17 corruption controls rejected`, in about 20 seconds. `--list` names the stages, `--stage NAME` runs one of them with its prerequisites, `--details` prints the boundary certificates, and `--json` prints the computed tables behind this report as JSON. The verifier reads the four pinned inputs, the five extracted Lean files and the four quoted records, and writes nothing. SymPy is used for one cross-check of cyclotomic polynomials.

*Response* *(private archive)* · [Benchmark](astra_w19_universal_analytic_tensor_stabilization.md) · [Independent verifier](../checks/fable_audit_w19_6p1_check.py) · [Prompt](web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md) · [Six anchors](../../STRENGTH_LEDGER.md#L13-L23)
