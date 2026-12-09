# Live Investigation Status (`STATUS.md`)

**Last updated:** 2026-12-09 11:18 (+07:00)
**Current phase:** **Stage B (Active Multi-LLM Building & Proving Relays)** — Wiki v2.1 validated, workspace restructured, dual-repo sync live (`artuskg/serious-integers-private` + `artuskg/serious-integers-public`).

---

## Active Pipeline

| Component | Status | Notes |
|---|---|---|
| **Stage A Forensics (Rounds 1–3 + External Pro/Sol Drop + JoseBrox Audit + Full Fable R1/R2 Mining)** | **COMPLETE** | All 41 Lean files cataloged, verified building blocks `B01`–`B13` extracted, 10-test benchmark suite `T01`–`T10` formalized. |
| **Wiki v2.1 Curation** | **COMPLETE** | Folded Fable's verified $N=8$ & $N=6$ smooth genus-1 counterexamples (`E_λ`, $j=11{,}090{,}466/2401$, quotient $j=740{,}772/49$, plane octic normalization $j=432/7$), Pure-Mathematical Filter Rule, and Multi-LLM Iterative Relay framing; 0 broken links, all SymPy checks passing. |
| **Repo Restructuring & Dual-Upstream Publication** | **LIVE** | Full workspace (with `history/`) pushed to `artuskg/serious-integers-private`; leak-proof curated export pushed to `artuskg/serious-integers-public`. |
| **Stage-B Wave 1 (Multi-LLM Iterative Attack Relays + Pro/Sol Web UI CUA)** | **LAUNCHING** | Collaborative Astra 6.2 max + Carbon + Fable 5.2 max (1 Fable per each of the 3 attack fronts) + self-contained Pro/Sol Web UI prompts via Sol medium CUA worker (<=8 concurrent sessions, 1 click/5s). |

---

## Standing Methodological Rules

1. **Pure-Mathematical Filter Rule:** Never reject or down-weight a mathematical framework due to missing upstream Mathlib libraries, custom formalization effort, or engineering timeline constraints. Only mathematical contradictions (*Widerspruch*), explicit counterexamples (*Gegenbeweis*), and proved obstructions count.
2. **Multi-LLM Iterative Relays:** Avoid siloed single-LLM lanes; pair models iteratively on shared targets through `wiki/inbox/` and periodic Curator merges.
3. **Zero-Leak Dual Publication:** `artuskg/serious-integers-private` stores everything including `history/` (old round outputs, scratchpads, rollouts, external drops); `artuskg/serious-integers-public` receives only a clean, validated export (`README.md`, `STATUS.md`, `PLAN.md`, `wiki/`, `attacks/`, `statements_only/`) with zero `history/` blobs in its git object graph.

---

## The Three Active Stage-B Chasms (from `wiki/pages/11-spec-tests-and-proof-attacks.md`)

1. **Global Diophantine Comparison & Specialization (Attacks #1, #2, #4):**
   Construct a nonzero relation-preserving comparison map $u : J_y^{\otimes w} \to L_y$ (or beat the two-prime ghost-cluster determinant rate $\frac{1}{2}\log 3$ / prove its optimality, or prove the one-point Subspace stabilization cutoff) passing `T01`–`T09` without paying $\sum(p-1)$ polynomial width or $d^{-n(n-1)/2}$ higher-jet ramification.
2. **Non-Abelian Critical-Line Artin Sign (Attacks #3, #5):**
   Prove $S_{\rho,w}(X) = o_\rho(\sqrt{X})$ for the single universal zero-free smooth weight `B08` (or a reduced $G$-equivariant $H^0$-to-jets index $\mathcal{W}_\chi(f_T) \ge -o(T)$) defeating $A_5$'s minimal degree-4 obstruction $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ (`T05`).
3. **Single-Embedding Hyperbolicity Bridge (Attack #6):**
   Resolve whether `SpecialWith` + witness-specific marked degeneracy at $\sigma(y)$ bypasses unrestricted pseudo-hyperbolic `H″` (noting Qin–Tian's Nov 30, 2026 compact Brody preprint omits `HyperbolicModulo` proper $\Delta$ and the log open-cone case).

*Note: Attack #7 (degree-1 octic contact data) was cracked by Fable's explicit smooth genus-1 curve $E_\lambda$ ($j = 2\cdot 177^3/7^4$); the remaining sub-question is matching $E_\lambda / G_4$ to its exact orbit among the 72 Belyi dessins & 19 torsion orbits and checking whether any other orbit survives.*
