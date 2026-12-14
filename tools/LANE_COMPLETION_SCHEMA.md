# Standard Research-Lane Epistemic Output Format & Completion Record (v2)

Every research, discovery, sparring, audit, or Web `6 Pro` deliverable must strictly separate **five epistemic buckets** so load-bearing mathematics is never contaminated by hunches or dead ends, while promising half-proofs and negative results are preserved cleanly for hindsight mining (`tools/build_hindsight_bundle.py`, `.ee/`).

---

## 1. The Five Mandatory Epistemic Buckets

Use these five distinct sections (or explicit subsection labels within List B / List A) in every major report:

1. **`LOAD-BEARING PROVED` (`PROVED-FULL | EXACT-COMPUTED | LEAN-CERTIFIED`):**
   - Exact theorem statement, exact quantifiers and hypotheses, exact proof/certificate/script binding, explicit `exec: false` (proof independent of script) vs `exec: true` (proof depends on finite computation) declaration, and **anti-Goodhart** disclosure of targeted non-vacuity/excluded/boundary tests (NEVER parade raw check or mutation counts as proof strength or set numeric check/mutation targets).
   - **3-Axis Claim Tagging (recommended on every load-bearing entry):** record `[logical_type | verification_status | validity_scope]`, where:
     - `logical_type`: `theorem | implication | equivalence | conjecture | counterexample`
     - `verification_status`: `unchecked | independent_audit | kernel_verified | refuted`
     - `validity_scope`: `universal | class | instance | finite_test`
   - **Rule:** Strictly proved or certified statements ONLY. A **verified implication** $A \Rightarrow B$ (e.g., `BMY => ABC` tagged `[implication | independent_audit | class]`) **belongs here** as a reliable inference rule — without ever claiming $A$ or $B$ is proved unconditionally. By contrast, an incomplete proof with an unproved intermediate step or missing lemma belongs strictly in Bucket 2. ONLY audited items in this bucket may be relied on as premises by downstream lanes.
2. **`CONDITIONAL / PARTIAL / NUMERIC` (`CONDITIONAL | SKETCH | NUMERIC`):**
   - Unproved conditional sketches, partial derivations missing a lemma, and finite numerical evidence that are **not** yet load-bearing.
   - Each entry MUST name the exact missing lemma / assumption and the smallest unresolved verification gate required for promotion to Bucket 1.
3. **`HUNCHES & UNEXPLORED BRIDGES` (`HUNCH | HALF-PROOF`):**
   - Explicit low-ego preservation of structural intuitions, half-built geometric/analytic bridges, suspicious coincidences, and abandoned ideas that could not close alone — preserved specifically so future Coach, Architect, or Full-Hindsight Archaeology passes can connect them across pillars.
   - **Rule:** Never hide hunches inside prose or delete them; label them explicitly so they are searchable (`--bucket hunch`) without ever masquerading as proved results. **Explicitly write `none` (or `[]`) when no genuine hunch exists (especially on pure audits) — never invent filler intuitions.**
4. **`FAILED / REFUTED / NEGATIVE REGISTER` (`REFUTED | BARRIER`):**
   - Exact failed claim or attempted mechanism, minimal counterexample or sharp obstruction, and **exact scope** (preventing both re-trying dead ends and over-generalizing refutations).
   - **Rule:** Every material entry here triggers an immediate 1-row update to `attacks/wave-20/ACTIVE_ERRATA.md`.
5. **`DO-NOT-REDO & KILL CRITERIA`:**
   - Settled dead ends / retired constructions (1-line reason each) plus atomic `IF -> THEN` kill criteria governing the next round.

---

## 2. Machine-Readable `completion_record` YAML Block (v2 — Backward-Compatible with 8-Field v1)

End every major deliverable and handback with this 10-field YAML block (`hunches` and `do_not_redo` are required on all Wave 20+/21 deliverables; literal `none` or `[]` is valid whenever empty; legacy 8-field v1 records remain valid):

```yaml
completion_record:
  proved: "<Bucket 1: strongest new proved/certified theorem(s) OR audited implication(s) [type|status|scope], with exact quantifiers>"
  open_assumptions: "<Bucket 2: unproved conditional sketches, missing lemmas, numeric caveats, or smallest unresolved promotion gate>"
  hunches: "<Bucket 3: genuine structural hunches, half-proofs, or cross-pillar bridges — or literal none / [] (never pad)>"
  refuted: "<Bucket 4: conjectures, mechanisms, or repair classes explicitly disproved with scope — or literal none (non-empty triggers ACTIVE_ERRATA.md)>"
  do_not_redo: "<Bucket 5: settled dead ends and atomic IF -> THEN kill criteria for the next turn — or literal none>"
  gate_c_delta: "0/6 (or exact anchor movement against STRENGTH_LEDGER.md)"
  research_leverage: "VERY_HIGH | HIGH | MEDIUM | LOW — <1-line reason>"
  audit_needed: "<specific sections/lemmas requiring independent review, or none>"
  next_attack: "<single highest-leverage follow-up test or pivot>"
  deliverables_sha256:
    report: "<path> <sha256>"
    verifier: "<path> <sha256>"
    inbox: "<path> <sha256>"
```

*(Web `6 Pro` runs emit the equivalent `=== CONTINUATION_STATE ===` block with `CLAIM REGISTER` [`PROVED-FULL | EXACT-COMPUTED | CONDITIONAL | SKETCH | NUMERIC | HUNCH/HEURISTIC | REFUTED | UNTOUCHED`], `HUNCHES & HALF-PROOFS`, `NEGATIVE REGISTER`, `DO-NOT-REDO LIST`, `A–E` kill criteria, and `GATE C`.)*

---

## 3. Research Leverage Rubric (Strictly Separate from Gate C)

Gate C measures only actual closure of the six universal anchors (`ABC`, `AXD`, `ERH`, `ARTIN`, `DED`, `GEOM`) in `STRENGTH_LEDGER.md`. **Research Leverage** measures whether a result materially changes the mathematical problem space, even when `gate_c_delta = 0/6`:

| Rating | Criteria |
|---|---|
| `VERY_HIGH` | Closes a universal anchor or an unconditional global component of one. |
| `HIGH` | Proved bridge changing the problem class (e.g. moving family $\to$ single fixed low-genus receiver); architecture-killing counterexample eliminating an entire natural repair class; or a decisive benchmark separating competing explanations. |
| `MEDIUM` | Sharp new equivalence with clear methodological leverage, substantive verified audit uncovering key qualifications/bugs, or tight quantitative improvement opening a concrete new attack regime. |
| `LOW` | Additional special cases of an already settled local theory, redundant reformulations without leverage, or Lean declarations adding no new mathematical content. |

---

## 4. Event-Driven Fresh-Context Scientific Coach Triggers (Non-Blocking)

A fresh-context, high-reasoning Coach session (rotating across model families, never a mandatory dispatch approval gate, and invited to prove new lemmas or counterexamples directly) should be triggered on:
1. New `HIGH` / `VERY_HIGH` P0 theorem (hunt immediate consequences & missed applications).
2. Refutation of a P0 candidate (identify weakest surviving variant).
3. Two consecutive stalled sparring rounds on a flagship lane (challenge the overall architecture).
4. Cross-family mathematical contradiction (isolate the exact disputed lemma).
5. Completion of a major persistent/BIG run (mine and rank surviving leads).
6. Periodic 6–8 hour independent strategic zoom-out.
