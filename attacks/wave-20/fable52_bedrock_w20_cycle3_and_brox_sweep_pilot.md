# Brox sweep pilot: audit of the harvest, the drops and the admissions · Cycle 3 reassessment · Fable

**Pin.** Repository `570b3e1cbc03c5ec64b7b668ba3af55c96e4e85a`. Five later commits (`ffbff66`, `6e71b67`, `c3d3256`, `b7efc92`, merge `861e12b`) enter through errata rows L179–L184 only. Brox snapshot refs, read with `git show` and `git diff --stat` only, nothing executed: `main 0de1eb34`, `pr-21 328e4725`, `pr-22 a47b418d`, `pr-23 48dadc33`, `br-ir76 8967e6f0`, `br-rag 65ef8d73`. Frozen triage sheet of 03:38Z: 56 lines, SHA-256 `7987ed253a0d980c3114e6a5010def26e0b992cf0bb96ab8a0e2407b09a27027`.

**Division of work.** Astra ran Stage 2 on the four admissions and on B7 (`astra63_w20_cycle3_and_brox_sweep_pilot.md`, landed at `ffbff66` while I worked). This seat audits Stage 0 and Stage 1. All source reading for Part A was done before I opened that report at `04:31Z`; the text was written afterwards and names Astra where it uses that report (B7, A.4 line 13). Section 6 lists what coincides and one exposure that touches the scorecard.

## 0. Verdict

1. **Stage 0 was not complete.** Of 33 new checkpoints on PR 21 the sheet itemizes 12. PR 23 has 1,196 changed files, not 30. The relative-addition branch holds `CP-E01..E27`, not `E01..E06`, and nothing of it is on `main`. One named ref is absent from the snapshot.
2. **False negatives: B3 and an item that was never listed.** IR69 and IR72 are stated as unconditional theorems (review pending upstream), and IR77–79 cite neither. `CP-IR59` compares all 41 archive files with the December papers and derives the content of Row 31; it sits in the 21 unlisted checkpoints.
3. **Mis-binned, not missed: B7, B6, B9, B10.** None deserved a Stage-2 slot. Three of the four drop reasons are false at source, and B7 and B10 hold the authors' own limit statements, which answer the Stage-2 questions on B1 and B2 without compute.
4. **False positives: B1 as a mechanism, B4 on relevance, B5 on relevance with a hidden `C1` premise.** B2 was the one correct admission and brings no gate credit: its qualitative content has the shape of the Tier-1 import `UnboundedVojta`, and the authors record that their template cannot reach the polylogarithmic clause by tuning.
5. **Votes.** (a) KEEP, (b) KEEP, (c) KEEP, (d) KEEP with a wake-condition field, (e) MODIFY.
6. **Cycle 3: `AMBER`** (`S8`, `S9` out). `S4 QUIET` held, zero persistent mid-turn contacts since v1.1. L63 ratified on its second cut. One `.ee/` fix: yes, the changelog move tables, selected by heading.
7. **Forced dissent:** the three walls should bound compute, not intake. The frontier names 18 of 41 files; the best row-level artifact of this delta, a 41-row statement map, fits no wall and was not listed.

## A. Part 1 · Audit of the pilot

### A.1 Stage 0: four counts that do not reconcile

| Sheet | Snapshot | Consequence |
|---|---|---|
| PR 21 "+33 commits", items IR68–IR79 | 33 checkpoints `CP-IR47..CP-IR79`; IR47–IR67 (21) unlisted | B2's actual dependencies (IR47–54, IR60) and `CP-IR51`, `CP-IR59` never reached the screen. Of the 21, the repository's record holds IR60–61 only (open-source search of 12 December) |
| PR 23 "30 files" at `5e22f8a2` | 1,196 files, 181,133 added lines (568 md, 353 py, 229 lean), one author account, commits within 4.5 hours; head moved to `48dadc33` | 30 is the default page size of a file-listing API, the likely source; "scoped subset" was chosen from 2.5 % of the bundle |
| B9 "`CP-E01..E06` ... largely merged/superseded" | `br-rag` head is `CP-E27` (12 December); `main` has 112 files under `checkpoints/`, none `CP-E` | "superseded" is unverified and false at file level |
| B9 `support-IR77-transport` at `63679bc2` | object not in the snapshot | cannot be audited here |

Also: B10 files `README` edits and `BOTTLENECKS.md` (+172/−68) under "administrative". They are the authors' public comparison table and their bottleneck register (A.2, B10).

### A.2 The seven drops

| Item | Drop reason on the sheet | What the source says | Verdict |
|---|---|---|---|
| **B3** · IR69 `71-tensor-polygon.md` | "IR77–IR79 subsume the earlier checkpoints" | Unconditional. For a Hermitian lattice of rank `a`, every plane of rank `t` in a GL-stable part of the `m`-th tensor power has degree at most `S_t(V,μ) + m·t·ξ(a)`, `ξ(r) = ½(log r + log(r!)/r)`; "There is no degree-of-definition term or discriminant term." None of IR77, IR78, IR79 cites IR68–IR75. | **False negative**, lemma level. Arakelov input for any multi-copy step on Row 18 or Row 02; not a mechanism for the small normal. Literature class (tensor slope inequalities); the note cites none. |
| **B3** · IR72 `74-marked-surface.md`, `74a` | same | Unconditional lower bound on the marked surface `P(2,3,1)`: for every exact degree `d ≥ 2`, sequences leaving every proper closed subset with `h_{K+B} − N^(1) ≥ (κ_d − o(1))·h_A/6` and `δ_F ≤ κ_d·h_A/6 + O_d(1)`. So `h_{K+B} ≤ N^(1) + c·δ_F + ε·h_A + O(1)` fails for every `c < 1`. | **False negative**. If it stands, the coefficient one on `logRoot F` in the bounded-degree clause of Row 39 (`VojtaConjecture.lean:350–354`, the same truncated form) is tight, and it is a control family for any proof of that clause. |
| **B6** · IR76, `CP-S03` | "conditional on surface inequality"; "Row 21 degree cutoff" | IR76 is conditional on the December inputs (IR53, IR60, IR67), not on IR42–44; rank one is unconditional. Theorems A and B are degree bounds with ineffective constants; Row 21 asks a height inequality with printed constants, and the upstream result that addresses Row 21 is IR59 §8, not IR76. `CP-S03` is an audit plus four lemmas; its §3 is used by the admitted B5 notes. | **Correct outcome, wrong reason.** Same hypothesis class as the admitted B2. Keep IR76 §2 (field cost `(1+l)²(W + δ_F + max r_i·h(θ_i))`) with the B2 strand. |
| **B7** · `CP-S06` | "task-planning note without standalone proved lemmas" | Its own words: "advisory planning record"; S06.2 is "A useful sharper **target**, not a proved transport"; "Changing fixed constants cannot fix this"; "No unconditional central gate passes." S06.1 is a short conditional specialization of IR60. | **Mis-binned.** No theorem slot is owed, and the alternative screening's "top Wall-1 mechanism" overstates it. It is the limit register of B2 and should travel with B2. Astra's audit shows the first exact-matching versions of S06.2 are obstructed. |
| **B9** · `br-rag` | "superseded/already-integrated" | 27 checkpoints of local cup and descent computations inside the upstream programme; the head note says its results are "not equivalences of the original absolute higher mapping spectra". | **Correct outcome, wrong reason.** No statement on an archive row. |
| **B10** · docs | "pure admin/docs" | `BOTTLENECKS.md` BN-11: "R77-C excludes a polylogarithmic cost by parameter tuning alone within this sufficient-cost architecture"; BN-10: "No larger finite window or twist/modulation average closes the sign gate." The dossier table lists this work as "Subpower degree loss" against the archive's "Polylogarithmic degree loss". | **Mis-binned.** Zero-compute status intake. Two sentences settle the Stage-2 questions on B2 and B1. |
| **B8**, **B11** | coordination issue; fork mirror | not inspectable in a git snapshot; nothing contradicts the sheet | no finding |

**The unlisted item.** `checkpoints/CP-IR59/statement-map.md` (146 lines) is a file-by-file table of all 41 archive statements against the December papers, with line numbers: 1 Match (Row 20), 1 Derived (Row 31), 1 Derived-partial (Row 32), 23 Partial, 15 Gap. `61-recurrences.md` derives the Row 31 content from Vojta Theorem A with its algorithm. That agrees with our paper closure, which also needs the algorithm and not only the inequality. The map lists Row 27 as Gap. It is conditional and claims no Lean check.

### A.3 The four admissions

| Item | Hidden premise? | Where the mechanism sits | Verdict |
|---|---|---|---|
| **B1** · IR74 | None. No Artin holomorphy assumed; classical meromorphy and the explicit formula. | `76-oriented-degrees.md` (1)–(2) express prime coefficients as index losses: linear in the character and local at each Frobenius class, the class closed by Carbon's Theorem 2B. `76b` is an equivalence (signed form ≥ 0 ⟺ a Hermitian matrix of size `N+2` is positive semidefinite for all `N`), with prime data growing exponentially in `N`. The lead note: "The global sign is open." | **False positive as a Wall 2 mechanism.** Keep `76b` as a finite negative certificate. |
| **B2** · IR77, IR78, IR79, `CP-S05`, `CP-083` | No `C1` (no mention of IR42–44 in the all-degree notes) and no final abc or Vojta inequality. Tier-2 inputs: the adelic comparison A.1(1)–(3), the packet results, the geometric witnesses; the authors: these are not certified. IR78 assumes a separation hypothesis that excludes the dead zone. | IR77-U common transport: one exceptional locus fixed before the field. | **Correct admission, no gate credit.** Qualitatively this is the shape of Tier-1 `UnboundedVojta` (Section 1.5); the increment is an explicit rate and a proof-search cut. Row 39's all-field clause is not reached, by the authors' own table. |
| **B4** · PR 22 | None; no surface inequality. | A lower bound `L(ψ) ≥ log λ_k + log(m/φ(m))` for homogeneous comparisons, level one optimal when a section of norm at most one exists. | **Relevance false positive.** A true optimality statement inside the upstream comparison. A lower bound cannot "eliminate level-raising losses"; nothing here bears on Row 02 transport or on `X^6`. |
| **B5** · PR 23, scoped | **Yes.** `rounds/124/Orders.md`, `125/Tail.md`, `126/Window.md` assume IR44.2 (gate `C1`); six more notes in rounds 131 and 138 cite IR44. | `rounds/137/Cutoff.md` is a correct dependency correction (Section 1.3). The "cubic Hodge" notes concern Frey curves of `A³ + B³`, and "ramification" a local plane index; `rounds/091` and `122` are equivalences with rational abc and with an open radical condition. | **Relevance false positive** for Wall 3, with one real correction inside. No statement on compact `X^6` or on cubic class groups. |

### A.4 Funnel deliberation (15 lines)

1. Recall failed before precision did. One admission of four was right for its stated reason; four drops of seven carried something to keep, and the best item was never listed. Fix intake first.
2. A harvest is complete only if its counts reconcile: commits in range against commits listed (33 against 12), files changed against files listed (1,196 against 30), refs named against refs fetched, checkpoint ranges read from the tree.
3. Harvest from trees at pinned SHAs (`diff --stat`, `ls-tree`). Listing previews and titles cost the pilot two of its four count errors.
4. Read the authors' status files first. `BOTTLENECKS.md`, the dossier table and the review boundary of `CP-S06` answered three Stage-2 questions before any agent time; the sheet dropped two of these three files.
5. The unit is a mechanism strand with its citation graph. "Subsumed" needs a citation and an equal or weaker hypothesis class. A conditional result cannot subsume an unconditional one.
6. Never read a hypothesis class off a title. Three flags were wrong (B2 "likely `C1`", B6 "surface inequality", B9 "merged"), and the one real `C1` dependency sat inside an admitted bundle.
7. Compare with the Tier-1 baseline before admitting. For B2 that single check prices the item.
8. Relevance is a sentence naming the archive clause that would change, with line numbers. Keywords ("Hodge", "ramification", "cubic", "level") produced both relevance errors.
9. Budget per repository in agent-minutes and sample through the bundle's own index. A per-item cap does not bound 181,133 lines written in 4.5 hours.
10. A correction is intake. The cutoff fix took minutes at source and two families confirmed it independently; it should never compete for a slot.
11. A row map is first-class. The statement map was the most on-target artifact in the delta and was invisible both to the range and to the wall gate.
12. Kill screens may cite only audited internal results. The sheet tested B3 against `KILL-CT1-SMALL-H`, which is void at source (Section 1.2).
13. Stage 2 works as run: few targets, proof level. Astra's audit confirmed the cutoff correction and sharpened an obstruction constant.
14. Do not scale the hand sheet as it is, do not admit a pull request as a unit, do not fill empty wildcard slots, do not execute harvested code.
15. Measure recall on every sweep: one family re-harvests one source from the tree without seeing the sheet. For arXiv the same rules hold with versions grouped per paper.

### A.5 Votes

- **(a) KEEP.** `S0-W / S0-C / S0-X` end the collision with archive Gates B and C; the sheet's "Gate C wildcard" reads like gate credit.
- **(b) KEEP.** Custody and dependency corrections, and the authors' limit statements, are verified at source and attached to the dependent strand at zero compute.
- **(c) KEEP.** A kill is stated against the item's own claim sentence. B1 fails as a mechanism and leaves a usable criterion; B3 was dropped whole although two lemmas stand.
- **(d) KEEP**, with one required field: the wake condition. `DROPPED` needs a positive reason from a closed list (formatting only, duplicate, superseded by citation, no statement on any row).
- **(e) MODIFY.** Keep the cap for foundational objects, chosen by object (IR62's base positivity, IR69's polygon), not by keyword. Add an uncapped class for row hits: an item whose own claim names an archive file gets a statement-level comparison whatever its wall.

## B. Part 2 · Cycle 3 reassessment

### B.1 Block 1 · board (14 lines)

1. Gates unchanged: Gate C 1/6 kernel anchors, 1/41 files kernel-compiled (Row 20), 3/41 Tier-1 paper (20, 31, 27). Gate D 0/6 and 0/41. This seat changes no archive file.
2. Order after the cut: the four Lean ports of Rows 31 and 27; the six open obligations of Row 05 (errata L180); Row 18 above its threshold; global signed tests for Rows 04 and 10; the low-ramification half of Row 25; Rows 09, 19, 28. Rows 02 and 39 (all-field clause) hold.
3. **Δ1 · Row 31 before Row 27 in the Gate C queue, and a paper audit of Row 27's two ports first.** `1ad91d1` returns `false` for both whole types; each file lacks two arguments. The upstream statement map derives the Row 31 content independently and lists Row 27 as Gap.
4. **Δ2 · Row 39 all-field clause: hold, no dispatch.** Tier-1 already gives one cut with `C_u·d^u·(1+δ_F)`. The upstream authors record that their template's order is optimal and that the polylogarithmic loss needs a new transport. Conditional polylogarithmic cost exists on restricted classes only (solvable normal closure, towers, boundedly generated fields; Section 2). Wake conditions: a certified A.1, or a transport outside that template.
5. **Δ3 · Row 18 is re-posed at its entrance threshold.** The threshold is `singleBound·(1 + h(L) + log|disc K| + Σ_T log Nv)`, with `singleBound` equal to 2 to a power of order `d^7·log^7 d` and the discriminant unnormalized. On circuit frames its failure is polynomial abc (block B46, my Cycle 2 Section 1.1; errata L184 states the `T`-unit equivalence, unchecked). Tests at moderate height and discriminant-side tests leave the board; the threshold in the frame and in `T` is the object.
6. Concurrence, now two families: global signed tests above local refinements on Wall 2 (Astra Δ2); Rows 22 and 23 on the conditional shelf.
7. **Forced dissent: the three walls should bound compute, not intake.** The frontier names 18 of the 41 files. A sweep gated to it cannot see a direct hit on the other 23, and in this pilot the one artifact that addresses every file sat outside the listed range and fits no wall. Admit by "names an archive statement"; spend by wall. I withdraw this if two further sweeps yield no row hit outside the walls.
8. Weight of `KILL-CT1-SMALL-H`: zero. The statement has the threshold `hlt` (Section 1.2). Found independently of errata L179, which says the same; row L181 retires the kill.
9. Weight of Carbon Gems 1–5: zero until audited (all `unchecked`). Gem 3(b) is Theorem 2B(1) again, down to the value −5, and by 2B(2) it vanishes on the two test characters that matter (Section 1.4).
10. Weight of the signed cell test for (5c) on `χ5`: one kill-only seat. A failure removes the route. In my reading a pass would rest on properties special to a Dirichlet character and would not transfer by itself (unchecked).
11. Weight of Astra's ramified estimate (6), `C = 43`: fenced. It covers `r > 1` with large point-field different only, and rests on four unchecked ingredients, one of them mine (DS-C).
12. Premises at risk: (i) the two Row 27 ports; (ii) the Tier-1 statements are `sorry`-bodied interfaces trusted by policy, and all three paper closures inherit that; (iii) A.1(1)–(3), the packet results and the geometric witnesses, uncertified by the upstream authors themselves, under every B2 and B6 statement; (iv) `C1` under three notes of PR 23, cited by six more.
13. Also at risk: (v) the frontier's Wall 2 rule ("must break on `χ3 − χ3'`") is weaker than Theorem 2B and should name `Θ_Art` and `Θ_Ded`; (vi) the chain behind (6).
14. Leaves the list: Theorem 2B(2) (re-derived, Section 1.4) and the Row 17 correction of L179 (`deg 3K_C = 6g − 6 ≥ 2g + 1` for `g ≥ 2`, so `|3K_C|` is very ample on every such curve).

### B.2 Block 2 · scorecard, v1.1 window `2026-12-12T23:36Z` to `2026-12-13T04:46Z`

**Grade: `AMBER`** (two signals out). Evidence: log rows 64–82 (3 `review`, 7 `ee_feedback`, 5 `ee_probe`, 2 `snapshot`, 1 `operator_reset`, 1 `cycle3_start`; no `packet`, `ack` or `decision` row), errata L174–L184, six landings, my probe.

| Signal | Grade | Evidence |
|---|---|---|
| `S1` kill latency | GREEN, qualified | No P0-class row is pending. The refutations of L176–L178 that touch a running seat are three scope guards on the lab's R10 §§1.37–1.41, matrix row 3, boundary delivery. Not auditable from the log: no `decision` row classifies them and no queued `packet` row exists. The lab's files do not mention L175–L178 after a further checkpoint. |
| `S2` stale builds | GREEN | None found in the four landings of the brief and the two after them (`570b3e1`, `ffbff66`), read at summary level; the three later commits through their errata rows only. L175's doublet sign was a new error, corrected by L176. |
| `S3` packet yield | GREEN, vacuous | Zero packets, zero acknowledgements due. |
| `S4` interruption load | GREEN | Rows 72 and 74: zero persistent contacts since v1.1 and zero mid-turn steers in this cut. Independent trace: the lab's checkpoint file cites a single steer epoch, the one of Cycle 1. |
| `S5` premise downgrades | GREEN, vacuous | No BUILD-ON packet exists. |
| `S6` quarantine | GREEN | Rows 71 and 78 record passing isolation and tiering checks, row 66 the tiering check that cleared the custody hold. |
| `S7` stability | GREEN | No landing consumed the void kill, and it is caught at this cut. The one reversal (Rows 22 and 23) is the operator's tier lock. |
| `S8` overhead | **AMBER** | Second cut over 60 minutes (C2: 81; C3 opened 03:51Z and this pass ends near `05:15Z`). By §5 the ladder reads `LITE`. Both times an audit rode inside the cut. Saves are in target. |
| `S9` shared memory | **AMBER** | Probe 0.39 s, Section 0 at 16.2 % of the pack, `check_ee` passing (rows 75, 78). Out: one gap reported twice and still open (changelog move tables, rows 75 and 79). Row 75 released non-kill traffic on the retrieval check alone; the rebuild and isolation receipts follow in row 78, and no packet left in between. |

- **`S4 QUIET` confirmed**, and with it zero persistent mid-turn steers since v1.1.
- **L63 ratified, second cut.** I confirm my C2 text unchanged: at every landing the coordinator rereads the roster lines, and a multi-round lane whose `cp_age` exceeds `max(45 min, 2 × median round)` gets one logged recovery message, never a second. Review by C5, revert on two false recoveries. With Astra (row 80) and Carbon (row 69) that is three families on two cuts. Under `QUIET` it cannot reach a persistent seat.
- **No new diff.** `fa7868a` already rewrote §3.1 (import decoupled, release rule changed) on operator approval, without a changelog row or version. Record it and L63 in one `v1.2` row with predicted effect and review date; nothing else this cycle.
- **Within v1.1, no diff needed:** one `decision` row per refuting errata row (P0 or boundary, with the reason) and one queued `packet` row per boundary digest. `S1` is then computable.
- **`S8`.** Count the cut from `cycle3_start` to the last Block 3 pass and dispatch audits as their own seats. Part 2 took roughly a third of this seat's `82` minutes (an estimate; the two parts were interleaved).

### B.3 Block 3 · `.ee/` quick check

- **Cap.** One probe, the brief's query at `--speed instant` and 4,000 tokens: exit 0 in 0.39 s, pack `repo-fast-sqlite`, 16,313 characters, no degraded flag. Section 0 holds 2,644 characters, 16.2 % of the pack. Astra's 21.28 % counts the item characters against the 12,000-character repository budget. Both are inside 22 %.
- **Content.** The first row was the right one (the `C1` gate on IR42–46). The other two matched rows were collisions on the bare token `S06`, a scout label in unrelated rows. None of IR69, IR74, IR76, IR77, IR79 is in the store, and the pack did not say so.
- **Decoupled import.** Row 78: the detached import took 21m20s for 1 imported and 49 skipped sessions, while Step 0 passes in seconds. The release rule still requires rebuild and isolation checks. Keep it.
- **Single fix: yes, demote the changelog move tables, by heading.** Measured offline with the exporter's own parser: the wiki tier is 1,345 records; `09-changelog.md` gives 93 of them and 234 kB; its `Files moved in vNN` and `Files edited in vNN` sections give 36 records and 103 kB, 44 % of the page's exported text and 0.5 % of the store. Do not select by table share: 114 wiki records are more than 80 % table, 66 of them outside the changelog, among them the inventory tables.
- **Predicted effect.** No move-table chunk among the first five results of a theorem query; provenance lookups by exact file name unchanged. Review at C4.
- **Queued for C4, not now:** match a compound label (`CP-S06`) before its atom (`S06`); print a zero-hit line for query labels absent from the store.

## 1. LOAD-BEARING PROVED

Every item here I checked myself at the source named. Tags are `[kind | check | scope]`; `independent_audit` means a second family reached the same result on its own.

### 1.1 Snapshot counts `[computation | unchecked | instance]`

All from git objects at the pinned refs.

- `ba5ade05..pr-21`: 33 commits. `checkpoints/` gains exactly `CP-IR47 … CP-IR79`. The sheet names IR68–IR79.
- The IR77–IR79 notes (`79-growing-degree.md`, `80-single-point.md`, `81-effective-degree.md`, `81a`, `81b`) contain no reference to IR68–IR75. They cite IR47–IR54 and IR60.
- `pr-21...pr-23` (merge base `a0264cb2`): 1,196 files, 181,133 insertions, no deletions, all under `research/comparison-notes/`; 568 `.md`, 353 `.py`, 229 `.lean`; 34 commits by one author between 16:05:35 and 20:36:33 (UTC−7) on 12 December. The sheet's `5e22f8a2` is one commit behind the head.
- `br-rag`: 28 commits ahead of `main`, checkpoints `CP-E01 … CP-E27`, head dated `2026-12-12T10:24:08+01:00`. `main` has 112 files under `checkpoints/`, none `CP-E`.
- `63679bc2` is not an object of the snapshot.
- `a26553bc..main`: 7 commits, as the sheet says. `ffcbb5c` changes `BOTTLENECKS.md` by +172/−68.
- `CP-IR59/statement-map.md`: 146 lines, 41 rows: Match 1 (`ExtendedRiemannHypothesis`), Derived 1 (`SkolemPositivity`), "Derived, partial" 1 (`SkolemProblem`), Partial 23, Gap 15 (among them `PolynomialValues` and `AbcInequalityRelative`).

### 1.2 Row 18 has a height threshold, so `KILL-CT1-SMALL-H` is void `[counterexample | independent_audit | instance]`

`exists_hyperplane_of_singleBound` (`EffectiveSubspace.lean:61–68`) carries the hypothesis `hlt` (lines 66–67; the norm in the last term is abbreviated here):

    singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |discr K| + ∑ v ∈ T, Real.log (absNorm v)) < affineHeight x

Each of `listHeight L`, `log |discr K|` and the sum over `T` is nonnegative, so every admissible `x` has `affineHeight x > singleBound r R d n`. By line 51, for Carbon's instance `r = 3`, `R = 4`, `K = ℚ` and the smallest `n = 0`:

    (16·8)^79 · (2^7 · 1 · 2^7) = 2^553 · 2^14 = 2^567,   singleBound 3 4 1 0 = 2^(2^567).

Carbon's test window is `2 ≤ H(x) ≤ e^1024`. No point of that window satisfies `hlt`. The premise "no lower threshold" (lines 277, 291 and 308 of Carbon's Track 1 report) is false, and the test cannot refute or support the file. For a field `K` the threshold also contains `singleBound · log |discr K|` with the unnormalized discriminant, so a point of moderate height over a field of large discriminant is excluded twice.

My transcript records this at `03:59Z`. Errata L179, committed at `04:22Z` and read by me after `04:29Z`, says the same and adds the independence condition of `Frames`. Two later rows agree: L181 retires the unrestricted small-height kill, and L184 lists the same exponent 567 for rank three. The threshold itself is older than the kill test: block B46 and Section 1.1 of my Cycle 2 report, landed before Carbon's report, both use `hlt`.

### 1.3 The cutoff correction is right `[counterexample | independent_audit | instance]`

`research/independent/81a-transfer-models.md`, same text at `pr-21` and at `main 0de1eb34`: line 102 sets `D = AP`, `P = p^(s−1)`; line 139 requires `4ωA ≥ 2ms+2`; line 143 concludes agreement through weight `(2ms+2)P`; line 163 truncates at cutoff `2ωD`.

Truncating a substitution at weight `K` gives agreement through weight `K` and no further. For the retraction `(x,y) ↦ (x,x)` and the pair `0`, `(y−x)^(K+1)`: expand `(y−x+u)^(K+1)`, keep the powers of `u` up to `K`, set `u = x−y`. The result is `(y−x)^(K+1) · Σ_{j≤K} C(K+1,j)(−1)^j = −(x−y)^(K+1)`, nonzero in weight `K+1`, where full substitution gives 0.

So line 143 needs `(2ms+2)P ≤ 2ωD = 2ωAP`, that is `ωA ≥ ms+1`. The printed test is `ωA ≥ (ms+1)/2`. At `(m, s, ωA) = (1, 2, 2)` the printed test reads `8 ≥ 6` and the needed one `4 ≥ 6`. In the box `m ≤ 5`, `2 ≤ s ≤ 7`, `ωA ≤ 59` exactly 207 integer triples pass the printed test and fail the needed one. `rounds/137/Cutoff.md` of PR 23 proposes `2ωA ≥ 2ms+2` and notes that doubling `A` repairs the data. `main` still prints line 139 unchanged.

Limit of this check: I did not reread the retraction proof in the Vojta manuscript. If its truncation lemma gave agreement through twice the cutoff, the printed test would suffice; the example above excludes that for the substitution step alone. Errata L179 reports the same instance.

### 1.4 Theorem 2B(2) re-derived; the Hankel value `[equivalence | independent_audit | universal]`

**Claim.** Let `Ψ` be a virtual character of a finite group and `g` an element of order `n`. The series `exp(−Σ_{m≥1} Ψ(g^m) T^m / m)` is a polynomial exactly when `Ψ` restricted to `⟨g⟩` is effective, and then its degree is `Ψ(1)`.

**Proof.** Write the restriction as `Σ_λ n_λ λ` over the `n` characters of `⟨g⟩`, with integers `n_λ`. The series equals `Π_λ (1 − λ(g)T)^{n_λ}`. The numbers `λ(g)` are the `n` distinct `n`-th roots of unity, so the linear factors are pairwise coprime and nothing cancels. The product is a polynomial exactly when every `n_λ ≥ 0`, and then its degree is `Σ n_λ = Ψ(1)`. ∎

With Chebotarev (every element is a Frobenius at infinitely many unramified places) this is Carbon's Theorem 2B(2): the reciprocal Euler factor of `Ψ` is a polynomial of degree `Ψ(1)` at every unramified place exactly when `Ψ` is effective on every cyclic subgroup. Errata L182 qualifies the surrounding claim: at ramified places the equivalence fails (`S_3`, `−1 + sgn + std`, inertia `C_3`: factor `(1+X)/(1−X)`, which I rechecked). The statement here is the unramified one.

**The three characters on `A_5`**, by hand on `C_2`, `C_3`, `C_5`. On `C_5`: `χ_4 = ζ+ζ²+ζ³+ζ⁴`, `χ_3 = 1+ζ+ζ⁴`, `χ_3′ = 1+ζ²+ζ³`. Hence `Θ_Art = χ_4 + χ_3′ − χ_3` restricts to `2ζ² + 2ζ³` and `Θ_Ded = 1 + χ_3 + χ_3′ − χ_4` to `3·1`, both effective; `θ = χ_3 − χ_3′` restricts to `ζ + ζ⁴ − ζ² − ζ³`, not effective. On `C_3` and `C_2` the two degree-three characters agree, so `θ` vanishes, and `Θ_Art`, `Θ_Ded` restrict to `2+ω+ω̄`, `1+ω+ω̄` and to `2+2ε`, `1+2ε` (`ε` the sign character).

**Hankel value.** For `θ` at a 5-cycle the series is `(1 + (1−φ)T + T²)/(1 + φT + T²)`, `φ = (1+√5)/2`, and its coefficients satisfy `r_m·r_{m+2} − r_{m+1}² = −5` for `m = 1, …, 12` (exact, SymPy). This is the constant of Carbon's Gem 3(b); Theorem 2B(1) reports the same value for its `H_3(θ)`. By the claim above the same minors vanish beyond the degree for `Θ_Art` and `Θ_Ded`: the Hankel test separates `θ` and nothing more.

### 1.5 The Tier-1 baseline for every all-degree claim `[implication | unchecked | universal]`

Specialize the Tier-1 interface `relative_truncated_height_inequality` (`trusted_imports/openai_math_0a7d702b/ComparatorChallenges/UnboundedVojta.lean:284–298`, body `sorry`, trusted by policy) to `b = 1` and `E = F`. Then `finrank F (pointField F P.val) ≤ 1` holds for every `F`-point, and `charge F F = 0` because every ramification index is one. The conclusion reads

    hKD x ≤ count M D.support P + η · hL x + C · (finrank ℚ F)^u · (1 + normalizedLogDiscriminant F)

with one closed set `Z` chosen before the heights, before `u` and before the field, and `C` independent of `F`. Read off the statement, not compiled.

So Tier-1 already gives a single exceptional set and the cost `C_u · d^u · (1 + δ_F)` for every `u > 0`. Taking the infimum over `u` gives a cost `f(d)(1 + δ_F)` with `f(d) = o(d^η)` for every `η > 0`. That is the qualitative shape of IR77.1, whose own line 27 reads "The bound is `o(d^η(1+δ_F))` for every fixed `η>0`" and "A power of `log(2d)` times `1+δ_F` would be stronger and remains open for arbitrary fields." The all-field clause of Row 39 (`VojtaConjecture.lean:355–359`) asks `C · log(2d)^B · (1 + logRoot F)`, which in these terms is `C_u = O(u^{−B})`: Astra's display (13) in the Track 1 report. The specialization is known in substance there; its use here is as the price check for B2.

### 1.6 Two small checks that agree with landed rows

- `deg 3K_C = 6g − 6 ≥ 2g + 1` for `g ≥ 2`, and a divisor of degree at least `2g + 1` is very ample. This agrees with the correction of L174 in errata L179.
- IR72a §2 at `d = 2` (exact, SymPy): the polynomial `t` has degree `54 = d(d+1)^{d+1}`, its finite critical values lie in `{0, 1}`, `z^{d−1}·t(1−t)/((z^d − 1)·t′)` is a polynomial of degree 54 with leading ratio `−1/54`, and `t` vanishes to order 10 at zero. One algebraic step of the construction, not the theorem.

## 2. CONDITIONAL / PARTIAL / NUMERIC

- **IR69 and IR72, as read.** `[theorem | unchecked | class]` Statements in A.2. The authors call both unconditional, and both notes carry the line "Independent review is pending." I read the statements and checked one step of IR72a (Section 1.6). Neither proof is audited here. IR69's geometric application still uses a conditional scalar input (IR58), by its own second paragraph. IR72 gives `κ_2 = 1/6` from a separate two-isogeny construction and `κ_d = (d−1)/(d(d+1)^{d+1})` for `d ≥ 3`. IR69 belongs to the literature class of slope inequalities for tensor products of Hermitian bundles (from memory, not looked up).
- **B2, as read.** `[theorem | unchecked | class]`, conditional. IR77.1: for every finite extension `F` and every `F`-point off one `Z` fixed over the base, `h_{K+D} ≤ N^(1) + ε·h_A + C′·Λ_F` with `Λ_F = (R + δ_F)·exp(C·R / L_d^{1/(2s−2)})`, `R = 1 + log 2d`, `L_d = 1 + log(2 + R)`. Inputs: the hypotheses of IR53 §§1, 7, 9, that is the geometric witnesses, the adelic comparison and the packet results of the December manuscripts. No algorithm is asserted for `Z` or the constants.
- **The rate of IR77 in the terms of (13).** `[computation | unchecked | instance]` Mine. Writing `exp(C·R/L_d^κ) ≤ C_u·d^u` with `κ = 1/(2s−2)`, the supremum over `d` sits where `L_d^κ ≈ C/u`, so `log log C_u` is of order `u^{−(2s−2)}`, between `(C/2u)^{2s−2} + log u` and `(C/u)^{2s−2} + log C` up to bounded terms. The all-field clause needs `log C_u = O(log(1/u))`. The conditional upstream rate is two exponentials away from the clause.
- **Restricted classes, from the upstream index, not audited.** IR61: fields with solvable normal closure have the conditional cost `W^6(W^2 + δ_F)`, `W = 1 + log 2d`. The frontier already carries IR61 (Row 39, exponent 8 to 4 on bounded composition factors). IR60 and IR67: towers and composita of root fields of small equations. IR76 §2: field cost `(1+l)²(W + δ_F + max r_i·h(θ_i))` for `l` generators.
- **IR76, as read.** Theorem A: `min(m,n) ≤ C·[ℚ(x,y):ℚ]` on Fermat curves; Theorem B: `[N]x ∈ V∖V_tor ⇒ N ≤ C_V·deg`. Conditional on IR53, IR60, IR67; rank one unconditional; no effective constants.
- **IR59, as read.** `61-recurrences.md` derives Skolem decidability and the content of Row 31 from Vojta Theorem A with its algorithm, and §8 a four-term bound for large exponents over a fixed field. Conditional on the manuscript. The map itself says it is "not a certification of the papers or a machine proof of the Lean files".
- **Measurements.** Probe: 0.39 s, 78 lines, 16,313 characters, Section 0 2,644 characters. Offline export count with the exporter's parser on the working-tree pages: wiki tier 1,345 records and 2,117,218 characters; `09-changelog.md` 93 records and 234,038 characters; its move and edit sections 36 records and 103,308 characters; 114 wiki records above 80 % table share, 66 outside the changelog. Store total 7,545 records by log row 78.
- **Not checked here:** Astra's estimate (6) with `C = 43` and the signed cell test (5c); Carbon's Gems 1, 2, 4, 5; the proofs behind B4 and `76b`; the Lean and Python files of PR 23 (none executed, none read).

## 3. HUNCHES & UNEXPLORED BRIDGES

Each with its cheapest test. All `[conjecture | unchecked | class]`.

1. **The IR72 sequences as hostile inputs.** Any argument for the bounded-degree clause of Row 39, or for the field term of Rows 01 and 03, has to survive the degree-two family with `κ_2 = 1/6`, where the coefficient of `δ_F` cannot drop below one. Test: evaluate the candidate inequality on that family first.
2. **Row 18 above `hlt` is a `T`-unit problem.** Stated in errata L184 (`L1`, `L2`, unchecked there), landed during this seat; my Cycle 2 Section 1.1 is its instance `(a, b, ab)`. Nothing is added here. It is the ground for Δ3. Test: that row's target `W1`, four-term units over `T = {2, 3, 5}`.
3. **`76b` as a refutation engine.** Stage `N` is one Hermitian matrix of size `N+2` over a cyclotomic field with an operator bound (9) on the removed terms; its least eigenvalue drifts linearly under a pole on the line and exponentially under a divisor point off it. A proposed sign mechanism for Rows 04 and 10 can be asked for its prediction at small `N`. Test: extend the matrix linearly to `θ` (the coefficients (1) are linear in the character), where the drift must be negative; the first `N` at which it shows measures the cost of the tool.
4. **Where the all-field clause is hard.** Upstream has conditional polylogarithmic cost for solvable normal closure and for fields with few short generators. What is left are fields with large simple factors and no short generators. Test: a reading task on IR61, asking whether it uses the adelic comparison or only the tower transfer.
5. **Two foundation objects for `S0-X`.** IR62 (every quotient of a specified lattice has nonnegative slope; "independent of any Diophantine conjecture" by its header) and IR69 (one polygon bounds every tensor test). Both are slope statements about a lattice built from an integer structure, and neither names an archive row. Test: one reading seat with one question, whether either bounds a quantity in the frame heights of Row 18 or in the Row 02 transport.
6. **The upstream map as a second board.** Join its 41 rows with ours. First rows: 27 (their Gap, our paper closure), 32 (their "Derived, partial"), 18 (their two missing items are the short equation of line 61 and the uniform threshold of line 50), 03 (their Gap names lines 25–36 and 54–57). Test: the join, minutes.
7. **Coverage gap of the three walls.** The frontier names 18 files. The 23 it does not name are Rows 01, 03, 06–08, 11–17, 24, 26, 29, 30, 33, 34, 36–38, 40 and 41: abc over fields, Roth and Ridout, the Mordell, Faltings, Shafarevich and Bombieri–Lang families, Szpiro and the Zilber–Pink pair. Test: count the row hits of the next two sweeps by wall membership.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

- **`KILL-CT1-SMALL-H` is void** (Section 1.2). Its premise is false at source. Errata L179 records it as QUALIFIED and L181 retires it; this seat is one more independent reading, with the threshold worked out on the test's own instance.
- **Six statements of the sheet are false at source:** "IR77–IR79 subsume the earlier checkpoints" (no citation, and a conditional result cannot subsume an unconditional one); PR 23 "30 files"; `CP-E01..E06` "largely merged/superseded"; B6 "conditional on `PR #21` surface inequality"; B2 "likely Moriwaki `C1`"; B10 "administrative / documentation only".
- **B4's wildcard hypothesis fails as posed.** The note proves a lower bound. A lower bound cannot remove a loss.
- **B5 is not a Wall 3 lead.** No statement on compact `X^6` or on cubic class groups. Three of its notes rest on IR44.2 and inherit gate `C1`.
- **B1 is not a Wall 2 mechanism.** Its prime coefficients are linear in the character and local at each Frobenius class, the class closed by Theorem 2B. Its global part, `76b`, is an equivalence whose sign the authors leave open.
- **Gem 3(b) is not an escape from the Wall 2 barrier.** It separates `θ`, which Theorem 2B(1) already kills, and passes `Θ_Art` and `Θ_Ded` (Section 1.4).
- **A polylogarithmic cost by tuning the IR77 template** is excluded by the authors' own result R77-C (as read).
- **My own corrections during the seat.** (i) Two counts in my draft were one too high, 113 checkpoint files and 147 lines: each had counted the footer line of my display filter. Found when I re-ran every count of Section 1.1 after a context compaction. (ii) I first credited log row 75 with an isolation check; it records a retrieval check only. (iii) My first event census stopped at row 80; row 81 was appended at `04:27Z`. (iv) My notes held two values of `κ_2`; both are right, for two constructions. (v) I had written that `61-recurrences.md` is a fourth derivation of Row 31; I cannot support the count and removed it. (vi) My frozen forced dissent was the strike of `KILL-CT1-SMALL-H`. Errata L179 turned out to carry the same strike, so it is a concurrence, and the dissent of B.1 line 7 replaced it. (vii) `S1`: see Section 6.

## 5. DO-NOT-REDO & KILL CRITERIA

- IF a Row 18 test point does not satisfy `hlt`, THEN the test says nothing about the file. Do not run `KILL-CT1-SMALL-H` in any variant of moderate height.
- IF an all-degree result is offered for Row 39, THEN compare it with Tier-1 first (Section 1.5). No credit toward the all-field clause for a cost that is not `C·log(2d)^B·(1+δ_F)` on one exceptional set. Do not tune the IR77 template toward it.
- IF a drop reason says "subsumed", THEN it needs a citation and an equal or weaker hypothesis class. Do not read a hypothesis class off a title.
- IF a pull request has more files than the sheet lists, THEN it is not admitted as a unit. Budget it in agent-minutes and sample through its own index.
- IF a note of PR 23 cites IR44, THEN it is under gate `C1`.
- IF an item is a correction or an authors' limit statement, THEN verify it at source and attach it to the dependent strand. Do not spend a slot.
- Do not execute harvested code. Do not count a filtered display with a footer line.
- Do not select changelog chunks for demotion by table share.
- Do not reread the steering log between the start of a review seat and its freeze.
- **Kill criteria for this report.** Section 1.2 dies if lines 66–67 of the archive file are not a hypothesis of the statement or if the arithmetic of `2^567` is wrong. Section 1.3 dies if the manuscript's truncation lemma gives agreement through twice the cutoff. The verdict on IR72 dies if its Theorem 1 fails review, and the verdict on IR69 if its Theorem 1 does. Change Δ1 is withdrawn if both Row 27 ports pass a paper audit. The dissent is withdrawn if two further sweeps yield no row hit outside the walls. The single `.ee/` fix is reverted if an exact file-name lookup loses a first-five result.

## 6. Provenance and disclosures

- **Read in full:** the frozen sheet; the protocol; log rows 72–82 and a key census of rows 64–82; errata rows L174–L184; the EE quickstart; `EffectiveSubspace.lean` (lines 20–70) and `FourTermEquation.lean`; upstream `rounds/137/Cutoff.md` and the three tables of `CP-IR59/statement-map.md`.
- **Read at statement level** (header, statement, scope paragraph, the lines cited): upstream IR69, IR72, IR72a, IR74, IR74b, IR76, IR77, IR78, IR79, IR79a, `61-recurrences.md`, `CP-S03`, `CP-S06`, `CP-E27`, `BOTTLENECKS.md`, the all-degree README, the index of the independent notes, the note of PR 22, about twenty notes of PR 23. In this repository: the cited ranges of `VojtaConjecture.lean`, `AbcInequalityRelative.lean` and `UnboundedVojta.lean`; the frontier; the Track 1 and hindsight reports of Carbon and Astra at the cited lines; the Row 31 and Row 27 compile report (lines 1–40); the lab's checkpoint file; `land_result.py:98–346` and `export_ee.py:440–482`.
- **Not read:** the other unlisted checkpoints of PR 21 beyond their index lines; `CP-E01..E26`; every `.py` and `.lean` file of the snapshot; about 550 of the 568 notes of PR 23; the December manuscripts.
- **Commands.** One `research_context.py` query, the one the brief permits. Read-only `git show`, `ls-tree`, `log`, `diff --stat`, `merge-base` and `cat-file -t` on the snapshot; nothing from it was executed. One import of `tools/export_ee.py` to call its parser on the working-tree pages; no export, no index rebuild, no `check_ee.py`, no Lean build. One SymPy script, 54 s, kept outside the repository (`spot_checks.py`, SHA-256 `090f16fe1a07d2fbdbca95529352ca03ca863a985c25b23dc72cb1d83926e3ec`). No tracked file was modified, nothing was deleted, nothing was committed.
- **Guarded reading.** I read repository and snapshot text through a line filter that withholds lines matching the standing list of protected words. Withheld and not shown: protocol lines 20 and 54, log row 62, one field of log row 78, two segments of errata L178, and two file names of PR 23 (counted, not displayed).
- **Independence, with one exposure.** At `04:24Z` I reread the log tail for roster evidence and displayed row 80, Astra's Cycle 3 line with its grade and vote labels, before my own grades were frozen. I froze at `04:29Z` and opened Astra's report only after that. On record in my transcript before the exposure: `S4` quiet, L63 ratifiable, `S3` vacuous, the `S8` overrun, the probe figures for `S9`, the coverage argument for vote (e), the funnel lessons, and `S1` leaning AMBER. After the exposure `S1` moved to GREEN, qualified, on the matrix-row-3 argument; Astra's row also has it GREEN. Treat my `S1`, my `S9` grade and my five vote labels as concurring with Astra, not as independent. Part A, Sections 1.2 to 1.5, the rank changes and the dissent of B.1 are mine.
- **Overlap with errata L179.** Astra's audit reached the `hlt` finding, the cutoff instance `(1,2,2)`, the limits of B4 and B7 and the conditional status of B2. Astra adds the constant `3/512` for B7, the note `R141` and the correction of L174, of which I checked the degree count only (Section 1.6). Not in Astra's report: Stage 0, B3, B6, B9, B10, `CP-IR59`, the Tier-1 price check. Rows L181 and L184, landed later, repeat the `hlt` finding, and L184 states the `T`-unit form of Row 18.
- **Moving HEAD.** Pin `570b3e1`. Five commits landed during the seat (`ffbff66`, `6e71b67`, `c3d3256`, `b7efc92`, merge `861e12b`). They enter through errata rows L179–L184 only; I opened none of the new reports except Astra's. Δ3 and hunch 2 were reworded after L184. The frontier changed in between; its row count is 18 at the pin and at `861e12b`.
- **Time.** `2026-12-13T03:53Z` to `05:15Z`, about `82` minutes, with one context compaction.
- **Seal.** The `report` digest below is the SHA-256 of this file with that one slot set to 64 zeros. The `inbox` digest is the plain SHA-256 of the entry.

### EE Feedback

- **Helped:** 0.39 s at `--speed instant`; Section 0 took 16.2 % of the pack and its first row was the `C1` gate on IR42–46, the one premise this audit had to test; the page-08 audit blocks gave the earlier pins.
- **Missing or noisy:** two of the three matched errata rows were collisions on the bare token `S06`; none of the five queried IR labels is in the store and the pack printed no zero-hit line.

```yaml
completion_record:
  proved: "[counterexample | independent_audit | instance] Row 18 carries the threshold hlt (EffectiveSubspace.lean:66-67); at r=3, R=4, K=Q it exceeds 2^(2^567), so KILL-CT1-SMALL-H is void (errata L179, L181 and L184 concur). [counterexample | independent_audit | instance] IR79a line 139 is too weak by a factor two; 2*omega*A >= 2ms+2 is needed, instance (1,2,2). [equivalence | independent_audit | universal] Theorem 2B(2) re-derived; the Hankel minor of theta is -5 and vanishes for Theta_Art and Theta_Ded. [implication | unchecked | universal] Tier-1 UnboundedVojta at b=1, E=F gives one exceptional set and the cost C_u*d^u*(1+delta_F), the qualitative shape of IR77. [computation | unchecked | instance] Snapshot counts: 33 new checkpoints on PR 21 (12 listed), 1,196 files in PR 23 (30 listed), CP-E01..E27, a 41-row statement map in CP-IR59."
  open_assumptions: "The Tier-1 interfaces are sorry-bodied and trusted by policy. IR69 and IR72 are unconditional by their authors' statement with review pending; I audited neither proof. The truncation lemma of the Vojta manuscript was not reread. My S1 and S9 grades and my five vote labels are not independent of Astra's log row 80 (Section 6). Delivery receipts for boundary digests are visible only to the coordinator."
  hunches: "IR72 sequences as hostile inputs for the field term of Rows 39, 01 and 03; Row 18 above hlt as a T-unit problem (errata L184); IR74b as a finite refutation engine for sign claims; the all-field clause concentrates on fields with large simple factors and no short generators; IR62 and IR69 as S0-X objects; the upstream 41-row map as a second board; the three walls leave 23 files unnamed."
  refuted: "[counterexample | independent_audit | instance] KILL-CT1-SMALL-H (Carbon Track 1, lines 277, 291, 308): the premise 'no lower threshold' is false; errata L179 already records QUALIFIED. Six sheet statements are false at source (subsumption of IR68-75, 30 files, CP-E01..E06 merged, IR76 on the surface inequality, B2 likely C1, B10 administrative). B4's wildcard hypothesis, B5 as a Wall 3 lead, B1 as a Wall 2 mechanism, Gem 3(b) as an escape."
  do_not_redo: "Do not run a Row 18 test below hlt. Do not credit B2 toward Row 39's all-field clause or tune the IR77 template for a polylogarithmic cost. Do not admit a pull request as a unit or read a hypothesis class off a title. Do not select changelog chunks by table share. Do not reread the steering log between the start of a review seat and its freeze."
  gate_c_delta: "0/6 and 0/41 from this seat. Gate C stays at 1/6 kernel anchors, 1/41 files kernel-compiled (Row 20) and 3/41 Tier-1 paper (20, 31, 27). Gate D 0/6 and 0/41."
  research_leverage: "MEDIUM - two upstream lemmas stated as unconditional (review pending) and a 41-row statement map recovered from the drops and the unlisted range; one void kill test priced; B2 priced against Tier-1 with an explicit rate gap; no new theorem."
  audit_needed: "Proof-level reading of IR72 Theorem 1 and IR69 Theorem 1 by a second family. Carbon's concurrence on striking KILL-CT1-SMALL-H. Operator ruling on the intake dissent and on the v1.2 changelog row. A 41-row join of the upstream map with the board."
  next_attack: "Paper audit of the two Row 27 ports (TVOne to OutsideCount, TVOne to SectionDescent); then the T-unit target W1 of errata L184 for Row 18; no dispatch on Row 39's all-field clause until a wake condition fires."
  deliverables_sha256:
    report: "attacks/wave-20/fable52_bedrock_w20_cycle3_and_brox_sweep_pilot.md cbb85a3eb1906cdb93759644d23805ee84e8b371166042e542f76a764a771005"
    verifier: "none; no standalone verifier was requested, and the scratch checks are listed in Section 6"
    inbox: "wiki/inbox/20261213-110000_fable52-w20_cycle3-brox-sweep-pilot_c3f2.md 112816d734038a26e40f01d9cf4622004e4a649f4d175e1b0bbf8fc0bdb37ee9"
```
