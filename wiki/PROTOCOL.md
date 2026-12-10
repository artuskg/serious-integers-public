# Knowledge Wiki Contribution & Parallel-Safety Protocol (`wiki/PROTOCOL.md`)

This wiki is the shared, canonical knowledge base for our multi-model forensic reconstruction of Levent Alpöge's Dec 8, 2026 announcement and `statements_only.tar` (41 Lean 4 statement files).

## Directory Layout

```text
wiki/
├── PROTOCOL.md          # This contract (immutable unless updated by Coordinator)
├── INDEX.md             # Master map, page summaries, and status dashboard (Curator-owned)
├── pages/               # Canonical topic pages (Curator-owned)
├── inbox/               # Append-only concurrent drop zone (ALL contributors write here)
├── archive_inbox/       # Processed inbox entries moved here after integration
└── ledger/
    └── merge_log.jsonl  # Append-only JSONL provenance log of every integrated contribution
```

## Parallel-Safety Rules (Zero-Race Design)

1. **Contributors NEVER edit `wiki/pages/*.md` or `wiki/INDEX.md` directly.**
   - Every contributor (Astra, Carbon, Fable, Coordinator) writes **only new, uniquely named files** into `wiki/inbox/`.
   - Filename format:
     `YYYYMMDD-HHMMSS_<agent-slug>_<topic-slug>_<4hex>.md`
     Example: `20261209-043012_carbon-r3_cyclotomic-width-wall_a7f3.md`
   - For shell-based writes, write to `wiki/inbox/.tmp.<unique>` first and atomically `mv` to the final filename (files starting with `.` are ignored by the Curator). Direct tool writes (`write_file`) to a unique filename are also safe.

2. **Required Frontmatter for Every `wiki/inbox/*.md` Entry:**
   ```yaml
   ---
   contributor: "<model / agent role / thread or task tag>"
   timestamp: "YYYY-MM-DDTHH:MM:SS+07:00"
   target_pages: ["04-q-habiro-jets.md", "09-open-problems-queue.md"]
   claim_type: "new_theorem | verification | refutation | correction | open_question | credence_update | repo_mining"
   evidence_level: "read | computed | derived | inferred | conjecture | lean-direct | lean-helper"
   sources:
     - "../../attacks/README.md#L1"
   ---
   ```
   Follow the frontmatter with concise, self-contained mathematical statements, exact proofs/counterexamples, and explicit note of any disagreement with existing canonical pages.

3. **Single-Curator Integration with Atomic Lock:**
   - Only a designated **Curator** pass modifies `wiki/pages/*.md` and `wiki/INDEX.md`.
   - Before touching `pages/`, `INDEX.md`, `inbox/`, or `ledger/`, the Curator acquires an atomic POSIX directory lock:
     `mkdir wiki/.curator.lock` (if it fails, wait or abort; write `owner` + `timestamp` inside; remove `wiki/.curator.lock` on exit).
   - For each non-dot file in `wiki/inbox/` (processed in lexicographical / timestamp order):
     1. Read the entry and verify its source citations against primary files when claims conflict.
     2. Integrate into the relevant `wiki/pages/*.md`, preserving attribution (`[Astra R2]`, `[Carbon R3]`, `[Fable R2 §2]`, `[Pro Cont 2]`, `[Sol P4]`, etc.) and evidence tags (`[read]`, `[computed]`, `[derived]`, `[inferred]`, `[conjecture]`).
     3. **Never silently erase disagreements:** if two models disagree on a derivation or credence, record both positions cleanly in a "Contested / Open" callout with attribution.
     4. Atomically move (`mv`) the processed inbox file to `wiki/archive_inbox/`.
     5. Append one JSON line to `wiki/ledger/merge_log.jsonl`:
        `{"ts":"...","curator":"...","inbox_file":"...","pages_updated":[...],"summary":"..."}`.
   - Update `wiki/INDEX.md` with current page statuses, key takeaways, and date/time of last curation pass.

4. **Strict Epistemic & Safety Rules:**
   - **NEVER** modify `statements_only/statements_only/` or the upstream `Absolute-shtukas-reverse-engineering` checkout under the operator’s `GitRepos` directory.
   - **Fixed working premise:** Assume Alpöge's 41 Lean statements are mathematically sound; be ruthless about gaps, bugs, or dead ends in *our* candidate reconstructions.
   - **Provenance first:** Every mathematical claim in `wiki/pages/*.md` must carry both an evidence tag (`[read]`/`[computed]`/`[derived]`/`[inferred]`/`[conjecture]`/`[lean-direct]`/`[lean-helper]`) and a source pointer.

5. **4-Layer Formal Specification Integrity Protocol (User-Approved 2026-12-09):**
   - **Direct Archive Anchoring:** Any formal Lean 4.34.1 theorem claiming a consequence of or implication between archived statements must `import` the exact unmodified `statements_only/statements_only/*.lean` module(s) and match the verbatim `Statement` type (never referencing `*.statement` `sorry` placeholders).
   - **Mandatory Non-Vacuity & Falsifiability Witnesses:** Every custom `.lean` blueprint introducing new structures or predicates must prove both `exists_nontrivial_satisfier` (positive nontrivial instance) and `exists_counterexample_without_key_hyp` (bad instance refuting the predicate when the key hypothesis is dropped) in the same file.
   - **Two-Gate Cross-Family Spec Review:** (Gate A) For new non-archive Lean targets, a different model family from the prover freezes a signature-only `.lean` stub before dispatch. (Gate B) Post-compile review splits Lean compilation + `#print axioms` + scratch vacuity attacks (Astra 6.2 max) from Math-to-Lean specification alignment (Carbon) and core-wall circularity review (Fable).
   - **Explicit Wiki Formal Tags:** Curator passes MUST distinguish **`[lean-direct]`** (compiles unchanged against unmodified `statements_only` imports or a Gate-A locked stub, `#print axioms` clean, Gate-B passed) from **`[lean-helper]`** (compiles cleanly on standalone helper structures, with the prose/Python bridge audited cross-family). See `tools/spec_integrity_checklist.md`.
