# Stage-B Building & Proving Workspace (`attacks/`)

This directory holds active Stage-B mathematical constructions, proof attempts, counterexamples, multi-LLM iterative cross-audits, and standalone runnable verification scripts (`checks/`).

## Workflow (Multi-LLM Iterative Relays)
1. **Select a shared target** from [wiki/pages/11-spec-tests-and-proof-attacks.md](../wiki/pages/11-spec-tests-and-proof-attacks.md) and import verified prerequisites from [wiki/pages/10-verified-building-blocks.md](../wiki/pages/10-verified-building-blocks.md).
2. **Run collaborative parallel + iterative relays** (Astra 6.2 max and Carbon attacking the same target, cross-auditing each other's constructions and counterexamples; deploying our one authorized final Fable 5.2 max run strategically where deep algebraic construction adds maximum leverage).
3. **Score every candidate explicitly** against the mandatory 10-test benchmark suite (`T01`–`T10`) using **only mathematical contradictions, counterexamples, and proved obstructions** (never Mathlib availability or formalization timeline heuristics).
4. **Verify computationally** with standalone scripts in `attacks/checks/` (Python/SymPy exact arithmetic or Lean 4) and submit verified findings straight into `wiki/inbox/` via `python3 wiki/tools/submit_inbox.py`.

## Directory Layout
- `checks/` — Standalone runnable verification & falsification scripts (copied cleanly to `serious-integers-public`).
- `wave-01/` — First Stage-B iterative relay wave (launched immediately after Wiki v2.1 validation and initial dual-repo publication).
