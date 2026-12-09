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
   evidence_level: "read | computed | derived | inferred | conjecture"
   sources:
     - "/abs/path/to/file#L10-L40"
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
   - **NEVER** modify `statements_only/statements_only/` or `<local-path>`.
   - **Fixed working premise:** Assume Alpöge's 41 Lean statements are mathematically sound; be ruthless about gaps, bugs, or dead ends in *our* candidate reconstructions.
   - **Provenance first:** Every mathematical claim in `wiki/pages/*.md` must carry both an evidence tag (`[read]`/`[computed]`/`[derived]`/`[inferred]`/`[conjecture]`) and a source pointer.
