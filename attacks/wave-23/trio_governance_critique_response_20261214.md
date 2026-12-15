# Wave 23 · Converged Trio Governance Critique Response & 1-Pass Cleanup / Freeze Plan

**Date:** `2026-12-14` (`13:00Z`) · **Status:** **OPERATOR APPROVED (`Go for 1-pass`)** · **Unanimous 3/3 Trio Verdict:** `Astra`, `Carbon Ultra A`, `Fable` (user-authorized Bedrock, `START`/`END` logged).
**Reviewed Inputs:** External Review #1 (inline operator paste, `11:02Z`) and External Review #2 (`2890609f`, *`history/machinery-review-20261214/README.md`* *(private archive)*, `review-queue.csv`, `revision-fixtures.patch`, `witnesses.md`, `check_w2.py`).

---

## Five Mandatory Epistemic Buckets (v2)

### 1. `LOAD-BEARING PROVED` (`GOVERNANCE-AUDIT | UNANIMOUS-3FAM`)
- **All factual findings of External Reviews #1 and #2 independently replicated (`exec: true`):**
  1. **Blind referee compliance theatre & bogus witnesses:** Wall-1 and Wall-2 referees fabricated `§5.1` trigger checklists and emitted two impossible Wall-2 witnesses (`D = 1762^2 k^2 - 4n` always divisible by `4`; `\Omega_3 = {1}` impossible under negation invariance). **Already fixed at `3c9b5c5b`** via *`private-archive`* *(private archive)* v1.0 (5-for-5 clean blind runs since: Row 31 breaker, Duel #1 3rd-fam Fable, Row 27 breaker, Duel #2 blind Fable, Wall-1 `W1.crossingPrice` alignment; coordinator `python3 -B` execution just caught an inline barycentric formula typo in Wall-1 Test 2!).
  2. **Anti-incrementalism false negatives & North-Star exclusion:** Verified by in-memory synthetic simulation across all 3 families: removing one of two premises inside an obstruction routes to `DORMANT_SHELF_I`; refuting `OBS-NS1-COMMON` is shelved (`needs two new instantiated wall deductions`); new mechanisms on Wall 1–3 obstructions are baseline-blocked; `obstruction_id: "none"` is shelved; `Row19.Supply` synthetic proof enters `QUEUE_F` because `OBSTRUCTIONS.json` is stale.
  3. **Test suite regression & under-declaration incentive:** `test_anti_incrementalism.py` fails (`7` failures, `15` errors) on `OBS-W2-SIGN` rev 2 (`39eebb35`); `pilot-scan` shows `1,034/1,034` `UNROUTED_LEGACY`, `0/6` active clocks, `333/334` ratings `HIGH`; `206/533` lab CPs declare empty `requires: []` (including `32/64` Wall-3 CPs, `23` of which cite other CPs in §1) and scan clean.
  4. **Wall-2 96-record taint granularity:** `96` records (`33` `verified_2fam`) reach refuted `CLM-W21-E3R3-001`, which bundles `(G), (P), (L), (R6), (R10)` (2-family verified core at [`ACTIVE_ERRATA.md#L296`](../wave-20/ACTIVE_ERRATA.md#L296)) together with refuted `(R12)`. The repair is **5 inbound edges** (`E3R3-002`, `E3R3-003`, `E4R1-001`, `E4R1-002`, `E4R1-004`), not 96 re-audits.
  5. **Replacement Wall-2 witnesses (`history/machinery-review-20261214/check_w2.py`):** Passed `python3 -B -O` and Fable hand-derivation (mask residues `±1, ±4, ±5, ±12, ±13, ±16 mod 61`, `D = 11,551,451,028 = 4t`, `B_31 = 31`, support in `[1/H, H]`), with logged caveats (`X=61` degenerate `q=1, h=1` regime, single `m=31` term, thin `0.496` vs `0.5` phase margin, clause `(G)` only).

### 2. `CONDITIONAL / PARTIAL / NUMERIC` (`ACTION-PLAN | 1-PASS-CLEANUP`)
- **Action 1 — Strictly Advisory Machinery & Cut List (Supersedes `trio_spec_anti_incrementalism_integration_for_t3m.md`):**
  - **PERMANENTLY ADVISORY:** `route-audit`, `DORMANT_SHELF_I`, premise clocks, and lexical leak flags hold **zero allocation authority**. Scientific review quota comes from closure-endpoint ancestry, refutations, and 1-in-10 calibration, never from a grade.
  - **CUT / DO NOT BUILD:** `claims.py award`, receipt infrastructure, `hypothesis_ack`, `opaque_requires_ack`, `DORMANT_SHELF_I` blind-quota blocking, `--enforce-thresholds` exit-10, `MIX F/B/I` and `audits avoided` board metrics, legacy keyword-leak calibration, `§5.1` trigger blocks in blind referee prompts, and `research_leverage` routing (re-key Coach trigger 1 to register diffs, kernel replays, and refutations). Demote tainted-baseline landing rejection (§5.5) and headline hype lint (`L1049-1050`) to **warnings**.
  - **KEEP ONLY:** self-award hard-fail in `preflight_cp.py`, `validate-obstructions` on staged `OBSTRUCTIONS.json` in `land_result.py`, `OBS-ID` in `requires` on new/changed conditional cards in `claims.py`, `--omit-awards` in `research_context.py`, and compact `~600`-char cap on new `ACTIVE_ERRATA.md` rows.
- **Action 2 — 7 Surgical `tools/anti_incrementalism.py` Fixes + Inline Rev-1 Test Fixtures (T3M, 1 Pass):**
  1. `L959-961`: Require 2 `NS1` wall deductions only for `discharged`/bridge/mechanism, NOT for kills/refutations.
  2. `L984-987`: Allow `B` when a named `current_open_premises` string is struck with the obstruction set unchanged.
  3. `L969-970` & `L1162-1165`: Structural lock on an `F`/`B` proposal or `obstruction_id: "none"` routes to coordinator triage, NEVER `DORMANT_SHELF_I`.
  4. `L511-512` & `L570-572`: `falsified` alias matching matches ONLY exact `OBS-` ID and exact `kernel_binders` tokens — NO `_` folding to space and NO matches inside `LIT:`/`EXT:` citations (prevents `OBS-R19-SUPPLY` `falsified` from poisoning `ManyTerms` and `Row19.Supply_trimmed`!).
  5. `L317-321`: Accept a receipt listed in any later closed snapshot's `prior_awards`.
  6. `pilot_scan`: Flag empty `requires: []` with checkpoint citations in body text as `UNDECLARED_INPUT` and disqualify as baseline.
  7. `L1049-1050`: Demote headline hype lint to a warning.
  - **`tools/test_anti_incrementalism.py`:** Freeze an inline rev-1 synthetic register fixture (replacing live-HEAD rev-1 assumptions AND Review #2's `rev == 1` live filter, which breaks when adding a 10th entry `OBS-R19-TRIM`); reduce live-register test to validates + `<= 12` open + full history replays; add regressions for fixes 1–7.
- **Action 3 — Post-Fix Coordinator Register & Graph Cleanup (Execute ONCE after T3M lands Action 2, then FREEZE):**
  1. **`tools/OBSTRUCTIONS.json` sync (keeps `<= 12` open):**
     - `OBS-R19-SUPPLY` rev 2 -> `status: "falsified"`, scoped to literal binder, pruned non-colliding keywords.
     - `OBS-R19-TRIM` rev 1 -> `status: "open"`, carrying `ManyTerms`, `Row19.marks_decoder_trimmed`, `Row19.Supply_trimmed`, rivals `C = A^{-1}` and `C = A`.
     - `OBS-W1-TENSOR` rev 2 -> `status: "open"`, retiring literal nonexistence rival, recording 3 isolated Lean pins (`Flat.width` Cauchy perimeter, `ColdPrice` `IsBlock` lower bound/additivity, `Layout.Res` trivial valuation/coincident grouping) + `MANIFEST.json`/Gate D.
     - `OBS-W3-MODEL` rev 2 -> `status: "discharged"` (3-fam + 5 primary papers + Lean `U6/U7/U8`) paired with a Row 25 open entry for `(P)` projected counting & universal simple-type price `(5)`.
  2. **Wall-2 5-edge `E3R3-001` clause split:** Keep `CLM-W21-E3R3-001` refuted; mint verified `(G)/(P)/(L)/(R6)/(R10)` successor claims citing `ACTIVE_ERRATA.md#L296` (no `requires` on `E3R3-001`); rebind `E3R3-002`, `E3R3-003`, `E4R1-001`, `E4R1-002`, `E4R1-004` to the clause each uses (1 cross-family diff review); split compound `requires` strings (`CP-W2-119 through 132`, etc.); declare missing Wall-3 §1 edges on promotion-endpoint ancestries (`116 -> 117 -> 136 -> 151`).
  3. **Log verified `W2:138` replacement witnesses** (`history/machinery-review-20261214/witnesses.md`, `check_w2.py` `-B -O` PASS + Fable caveats above).
- **Action 4 — Fifth Principle (Sunset & Plumbing Freeze):**
  - After Actions 1–3 land, **FREEZE governance/plumbing**. No new validator without removing an existing one. Any machinery component that cannot name one referee-confirmed mathematical decision it improved within 14 days is deleted.

### 3. `HUNCHES & UNEXPLORED BRIDGES` (`HUNCH | HALF-PROOF`)
- `none`

### 4. `FAILED / REFUTED / NEGATIVE REGISTER` (`REFUTED | BARRIER`)
- **Automated Audit Allocation Authority (`REFUTED` by synthetic replay):** Giving `anti_incrementalism.py` control over blind referee allocation suppresses genuine conditional advances (one-of-two premise discharge), `OBS-NS1-COMMON` refutations, and `obstruction_id: "none"` exploratory proofs while letting empty-`requires` cards pass clean.
- **Review #2's `rev == 1` Live-Filter Patch Alone (`QUALIFIED`):** Fixes `OBS-W2-SIGN` rev 2 today, but breaks `test_nine_entries_and_cli` the moment `OBS-R19-TRIM` (#10) is appended; superseded by inline rev-1 synthetic fixtures.

### 5. `DO-NOT-REDO & KILL CRITERIA`
- Do not build `claims.py award`, receipt infrastructure, `hypothesis_ack`, `opaque_requires_ack`, or `DORMANT_SHELF_I` quota starvation.
- Do not sync `OBS-R19-SUPPLY` to `falsified` in `tools/OBSTRUCTIONS.json` before T3M lands `anti_incrementalism.py` fixes #4–#5 and the inline rev-1 test fixtures.
- Do not spend further Trio or T3M cycles expanding governance machinery once this 1-pass cleanup lands.

---

```yaml
completion_record:
  proved: "[implication | independent_audit | class] Unanimous 3-family Trio governance critique audit (Astra + Carbon Ultra A + Fable Bedrock) replicated External Reviews #1 and #2, locked advisory-only routing, specified 7 surgical anti_incrementalism.py fixes + inline rev-1 test fixtures + 1-pass OBSTRUCTIONS.json/5-edge W2 cleanup, and verified replacement W2:138 witnesses."
  open_assumptions: "Awaiting T3M Item 3 review completion + Item 5 + 1-pass anti_incrementalism.py/test patch before executing OBSTRUCTIONS.json sync and 5-edge W2 E3R3-001 clause split."
  hunches: "none"
  refuted: "Automated audit-allocation authority via DORMANT_SHELF_I, blind referee §5.1 compliance checklists, research_leverage discrimination (333/334 HIGH), and live-filter rev==1 test fixtures upon adding a 10th obstruction."
  do_not_redo: "Do not build Item 6b award/receipt/shelf-blocking machinery; do not sync OBS-R19-SUPPLY before anti_incrementalism.py alias/fixture fixes land; freeze plumbing after 1-pass cleanup."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "HIGH — removes anti-North-Star bureaucracy, prevents suppression of partial advances/exploratory work, and unblocks clean register sync and plumbing freeze."
  audit_needed: "Independent Astra code review on T3M 1-pass anti_incrementalism.py patch + 1 cross-family diff check on 5-edge W2 E3R3-001 clause rebinding."
  next_attack: "Dispatch revised advisory-only 1-pass spec to T3M immediately; focus all research seats on Track 2 unifying theory, Wall 3 (P)/(5), Wall 1 OBS-W1-PRICE, and Row 31 PersistentCover."
  deliverables_sha256:
    report: "attacks/wave-23/trio_governance_critique_response_20261214.md detached"
    verifier: "history/machinery-review-20261214/check_w2.py"
    inbox: "none"
```
