# Master Research & Orchestration Plan — Alpöge Dec 8, 2026 `statements_only.tar` Investigation

**Workspace:** `<local-path>`
**Fixed Working Premise:** Levent Alpöge and his anonymous colleague's proofs of all 41 statements in `statements_only/statements_only/` exist and are mathematically sound. Reverse-engineer the hidden "right definition" and core theorem(s) while ruthlessly testing and refuting weak candidates.
**Pure-Mathematical Filter Rule (User-Confirmed 10:53):** NEVER kill or down-weight any candidate mathematical architecture because of missing upstream Mathlib libraries, custom Mathlib extension effort, or human/computer formalization timeline constraints ("couple days after GRH"). **ONLY mathematical contradictions (*Widerspruch*), explicit counterexamples (*Gegenbeweis*), and proved obstructions count.**
**Read-Only Protected Sources (NEVER modify):**
- `statements_only/statements_only/` (41 Lean 4 statement files, 7,424 lines)
- `<local-path>` (JoseBrox repo clone)

---

## Completed Phases
- **Phase 1 — Blind Round 1:** Independent forensic analysis by Coordinator + Astra 6.2 max (`history/rounds/round1/astra_round1.md`), Carbon (`history/rounds/round1/carbon_round1.md`), Fable 5.2 max (`history/rounds/round1/fable_round1.md`, 6.1 MB rollout backed up).
- **Phase 2 — Cross-Pollinated Round 2 + Early Fable Rollout Mining:**
  - External takes ingested (Dehaye thread + grid diagram, Rubinstein's page, Sol 6.2, 6-Pro ×2, nasqret).
  - Astra 6.2 max R2 (`history/rounds/round2/astra_round2.md`) and Carbon R2 (`history/rounds/round2/carbon_round2.md`) completed.
  - Fable R2 v1 failed on `[reasoning_extraction]` safeguard; relaunched as Fable R2 v2 (`r2-fable-5-2-max-v2`) with neutral report phrasing.
  - Early Fable R1 + R2-up-to-01:50 rollout mining completed by Astra (`history/rounds/round2/astra_fable_mining.md`) and Carbon (`history/rounds/round2/carbon_fable_mining.md`).
  - Coordinator post-R2 leading hypothesis persisted at `history/scratchpads/coordinator_hypothesis_r2.md`; external R3 critiques saved at `history/rounds/round2/external_r3_critiques.md`.
- **Phase 3 — Pro/Sol 4-Prompt Drop Ingestion & Fable R2 04:22 Freeze:**
  - All 20 files from the 2 Pro continuations + 4×4 Pro/Sol prompt runs saved and cataloged in `history/external_drops/INDEX.md` (including `arithmetic_framework_attack.md`, `arithmetic_framework_checks.py`, `pro_continuation_02.md`).
  - Fable R2 v2 frozen at 04:22 (9.1 MB JSONL, 6 compactions, 28 KB written §3+§2 notes + 1.37 MB new thinking delta across 49 blocks) in `history/rollouts/extracted/` with block TOC (`2ec2ea6a_delta_0150_to_0422_TOC.md`).
  - Parallel-safe wiki protocol authored at `wiki/PROTOCOL.md` (append-only `wiki/inbox/`, atomic POSIX directory lock `wiki/.curator.lock`, single-Curator merges into `wiki/pages/`, immutable `wiki/archive_inbox/` + `wiki/ledger/merge_log.jsonl`).

---

## Active Phase (Phase 4 — Parallel Execution in Progress)
Five background runs are currently active:
1. **Round 3 Audit — Astra 6.2 max** (`r3-audit-astra-6-2-max`): auditing `history/external_drops/` (20 files), directly mining `<local-path>`, and stress-testing `history/scratchpads/coordinator_hypothesis_r2.md` + `round2_fable_notes.md` §3.
2. **Round 3 Audit — Carbon** (`r3-audit-carbon-default`): same Round 3 audit scope independently on Gemini 4 Carbon.
3. **Fable R2 04:22 Snapshot Mining — Astra 6.2 max** (`mine-fable-r2-0422-astra-6-2-max`): auditing Fable's written §3+§2, mining the 1.37 MB thinking delta (`01:50 -> 04:22`), and delivering an explicit **YES/NO value verdict** on whether Fable's R2 work warrants one final Fable run.
4. **Fable R2 04:22 Snapshot Mining — Carbon** (`mine-fable-r2-0422-carbon-default`): same Fable R2 04:22 mining + explicit **YES/NO value verdict**.
5. **Wiki Architect — Astra 6.2 max** (`wiki-architect-astra-6-2-max`): building `wiki/` v1 (10 canonical pages `00-executive-synthesis.md` .. `09-open-problems-queue.md`, `INDEX.md`, `tools/submit_inbox.py`, `tools/validate_wiki.py`) from all stable artifacts on disk.
6. *(Still running passively)* **Fable R2 v2** (`r2-fable-5-2-max-v2`): left undisturbed; NOT blocking Phase 4/5.

---

## Remaining Phases
- **Phase 5 — Collect Phase 4 Outputs & Queue into `wiki/inbox/`:**
  - As each of the 4 research tasks completes, collect its result via `task_status`, archive its output under `history/rounds/round3/`, and submit structured contribution entries into `wiki/inbox/` (using `wiki/tools/submit_inbox.py` or atomic unique files).
  - Verify `wiki-architect-astra-6-2-max` finished cleanly and passed `wiki/tools/validate_wiki.py`.
- **Phase 6 — Fable Gating Decision & Proof-Oriented Wiki Curation Pass:**
  - **Fable Final-Run Gate (User Rule):** Check Astra & Carbon's explicit YES/NO value verdicts on Fable R2 04:22.
    - **Default:** Do **NOT** launch any new Fable run.
    - **Exception:** ONLY if **both** Carbon and Astra agree that Fable's R2 work produced great unique mathematical value may we start **at most one final Fable run** (and if started, use clean non-safeguard report phrasing, section-by-section persistence, and feed its output into `wiki/inbox/`).
  - **Fable R2 v2 Completion Hook:** Whenever `r2-fable-5-2-max-v2` finishes for good, snapshot its post-04:22 delta, extract its final digest, and fold it into `wiki/inbox/` (or trigger a focused delta-mining pass if substantial new sections like §1/§4/§5/§6 were written).
  - **Curator Merge & Reorientation Pass (Astra 6.2 max):** Merge all queued `wiki/inbox/*.md` contributions (Round 3 Astra + Carbon, Fable 04:22 mining Astra + Carbon, Coordinator's proof-workbench directive, any Fable final tail) into `wiki/pages/*.md`, shaping the wiki directly as a **building & proving workbench** (adding `10-verified-building-blocks.md` and `11-spec-tests-and-proof-attacks.md`, linking every forensic constraint to concrete pass/fail tests and target lemmas).
- **Phase 7 — Unified Reverse-Engineering Synthesis & Attack Blueprint:**
  - Deliver our sharpest consolidated reconstruction of Alpöge's hidden definition, core theorem(s), verified building blocks, exact remaining chasms, credences, and a concrete ranked blueprint of **Phase 8+ proof & construction targets**.
- **Phase 8+ — Active Building & Proving (Multi-LLM Iterative Relays on Top of Wiki v2.1+):**
  - **First (v2.1 Curation):** Fold Fable's explicit $N=8$ & $N=6$ smooth genus-1 counterexamples (`E_λ`), completed §§1/4/6 gems, and the Pure-Mathematical Filter Rule into `wiki/` and re-validate BEFORE launching Stage-B attacks.
  - **Iterative Multi-LLM Attack Relays (NO single-exclusive-LLM silos!):** Pick 1–2 highest-leverage Stage-B targets per wave from `11-spec-tests-and-proof-attacks.md` and run **Astra 6.2 max and Carbon collaboratively and iteratively** on the *same* target(s) (each pushing constructions, checking proofs, hunting counterexamples, and cross-auditing via `wiki/inbox/` + Curator merges).
  - **Strategic Deployment of ONE Authorized Final Fable 5.2 max Run:** Deploy our unanimous-YES single surgical Fable run where deep algebraic/diophantine construction adds maximum leverage in an iterative relay (with an early-write rule to avoid compaction loops).
  - Every proved lemma, explicit counterexample, or Python/SymPy/Lean 4 verification feeds straight back into `wiki/inbox/`.
