# Master Research & Orchestration Plan — Alpöge Dec 8, 2026 `statements_only.tar` Investigation

**Workspace:** `<local-path>`
**Fixed Working Premise:** Levent Alpöge and his anonymous colleague's proofs of all 41 statements in `statements_only/statements_only/` exist and are mathematically sound. Reverse-engineer the hidden "right definition" and core theorem(s) while ruthlessly testing and refuting weak candidates.
**Pure-Mathematical Filter Rule (User-Confirmed 10:53):** NEVER kill or down-weight any candidate mathematical architecture because of missing upstream Mathlib libraries, custom Mathlib extension effort, or human/computer formalization timeline constraints ("couple days after GRH"). **ONLY mathematical contradictions (*Widerspruch*), explicit counterexamples (*Gegenbeweis*), and proved obstructions count.**
**Read-Only Protected Sources (NEVER modify):**
- `statements_only/statements_only/` (41 Lean 4 statement files, 7,424 lines)
- `<local-path>` (JoseBrox repo clone)

---

## Cross-Family Model Roles & Audit Discipline (User-Approved 2026-12-09)
To eliminate single-family blind spots and circular self-audits (GPT specs → GPT solves → GPT reviews), Stage B enforces strict cross-family role allocation:

1. **Carbon (Gemini 4 Carbon):** **Mandatory cross-family adversarial auditor of ALL GPT Web-UI (`Pro` & `Sol Extra High`) returns** before Wiki promotion, plus heavy symbolic-algebra proofs, obstruction tightening, and Front 2/3 local relays.
2. **Astra 6.2 max (GPT-6.2):** **Wiki Curator** (merging validated `wiki/inbox/` entries into `wiki/pages/` and syncing dual-repo exports), **Lean 4.34.1 compiler/verifier** for all formal blueprints, exact arithmetic-geometry / modular-symbol constructions, and **cross-family auditor of Carbon and Fable** (not sole mathematical auditor of GPT Pro/Sol runs).
3. **Fable 5.2 max (Claude Fable):** **Approved for ongoing surgical paradigm-breaking breakthrough relays (1–2 per wave)** on consolidated multi-front walls *after* Astra, Carbon, and Pro/Sol have mapped the terrain and isolated the sharpest negative theorems. *(Operational rule: use neutral report-section persistence wording; never mention internal thinking/compactions.)*
4. **ChatGPT Web-UI Model Ladder, 3-Subscription Pool, Rolling Refill & Continuation Cap 5 (Updated 23:17):**
   - **Three Authorized Browser Profiles / ChatGPT Pro Subscriptions** (always confirm observed signed-in account & workspace per profile; NEVER log out, switch accounts, or use profile ordinals):
     1. **`Primary Pro Pool #1`:** Active default (`100` `6-Pro`/week + `100` `5.6-Pro`/day).
     2. **`Secondary Pro Pool #2`:** Quota overflow for `6-Pro`, and parallel subscription #2 for `5.6-Pro` Lean formalization **if** `Wave 4L` proves `5.6-Pro` suitable.
     3. **`Tertiary Pro Pool #3`:** Parallel subscription #3 (`100` `6-Pro`/week + `100` `5.6-Pro`/day) for `5.6-Pro` Lean backlog catch-up **if** `Wave 4L` proves `5.6-Pro` suitable (and overflow for `6-Pro`).
   - **Model Selection & Concurrency:**
     - **`GPT-6-Pro`:** Core mathematical breakthroughs, adversarial prove-vs.-refute pairs, and hardest direct-Lean proofs.
     - **`GPT-5.6-Pro`** (selected via `Thinking effort` → slider `5/5` (`6 Pro >`) → dropdown `GPT-5.6` → pill `5.6 Pro`): High-volume `[lean-direct]` formalization lane — currently being calibrated in Wave 4L (`4` tiered direct-Lean proofs on `Primary Pro Pool #1`). If `W4L` passes Astra's Lean 4.34.1 + Gate-B audit, scale across all 3 subscriptions (`~8` concurrent per sub, carefully verifying safe per-sub concurrency).
     - **`Sol Extra High`:** Broad 41-file structural/combinatorial sweeps when needed.
   - **Mandatory Error-Screenshot Escalation:** On **any** UI, quota, rate-limit, model-picker, download, or CDP error, the CUA worker must stop on the affected lane and immediately report back to the coordinator **with a screenshot** for guidance — never retry blindly or improvise workarounds.
   - **Direct `statements_only`-Importing Lean 4.34.1 Requirement (User-Approved 23:06):** Put the brunt of Lean formalization on Pro (`6-Pro` / `5.6-Pro`), requiring direct Lean 4.34.1 proofs that `import` the exact unmodified `statements_only/statements_only/*.lean` files and prove the actual target declarations (`Statement → Statement`, zero dummy wrappers, zero `sorryAx`, zero custom axioms), verified locally by Astra 6.2 max.
   - **Flexible mix, rolling refills & continuation cap `5`:** Keep active lanes saturated (`~8` concurrent per active subscription, rolling refills after Carbon audit, continuation cap `5` on converging Pro threads, fresh-chat fork after audit catches; never use `.zip` bundles).
   - **Parallel Carbon audits:** Fan out `2–4` parallel Carbon auditors per wave so cross-family verification never bottlenecks.
5. **Sol medium CUA Worker (`stageb-w1-cua-sol-medium-v3`):** Single-tab-per-profile Web UI operator (Tab 1 of `Primary Pro Pool #1` by default; `Secondary Pro Pool #2` and `Tertiary Pro Pool #3` Tab 1 activated only once authorized for `6-Pro` overflow or post-`W4L` `5.6-Pro` Lean scale-up; zero extra tabs, Chat ONLY / Work OFF, native Computer Use ONLY, $\le 1$ click/5s, timer-based waking only, mandatory screenshot escalation on any error).

---

## 4-Layer Specification Integrity Protocol (User-Approved 2026-12-09)
To prevent specification drift, vacuous formalizations, and tautological wrappers (such as `W3-02`/`W4-03` zero-weight vacuity, `W4-04` tautological product-wrapper equivalence, and `W4-07` nonsmooth zero-distance leakage), every formal Lean 4.34.1 deliverable from Wave 4L/Wave 5 onward obeys four persistent rules (detailed in `tools/spec_integrity_checklist.md` and `wiki/PROTOCOL.md`):

1. **Direct Archive Anchoring:** Any formal proof of a consequence of or implication between archived statements MUST `import` the exact unmodified `statements_only/statements_only/*.lean` module(s) and match the verbatim `Foo.Statement` type (never re-declaring simplified copies, never referencing `Foo.statement` `sorry` placeholders).
2. **Mandatory Non-Vacuity & Falsifiability Witnesses Inside Every Custom `.lean` File:** Any blueprint introducing a new structure or predicate not already in `statements_only/` MUST include two compiled companion theorems in the same file:
   - `exists_nontrivial_satisfier`: a concrete nontrivial instance satisfying all hypotheses (rules out inconsistent/empty assumptions).
   - `exists_counterexample_without_key_hyp`: a concrete bad instance (zero weight, pole-bearing Euler product, nonsmooth partner, non-Hecke ratio, etc.) refuting the formalized predicate when the key mathematical hypothesis is dropped.
3. **Priority Cross-Family Specification Review (Two Gates, Different Family from Prover):**
   - **Gate A (Pre-dispatch Spec Lock):** For new non-archive Lean targets, a different model family (Carbon or Fable when Pro will prove; Astra when Carbon/Fable designs) freezes a signature-only `.lean` interface stub (`def`s + exact `theorem` type + falsifiability checks, zero proof) *before* dispatching the Pro run. The prover must import and satisfy that locked stub verbatim.
   - **Gate B (Post-compile Adversarial Spec Attack):**
     - **Astra 6.2 max:** compiles unchanged on pinned Lean 4.34.1 + Mathlib, audits `#print axioms` (`0` `sorryAx`, `0` custom axioms), and writes adversarial scratch Lean proofs attempting to break the spec via trivial witnesses or tautological equivalences.
     - **Carbon (Gemini 4 Carbon):** performs a line-by-line **Math-to-Lean Spec Audit** comparing the exact Lean type against the prose theorem and mathematical intent.
     - **Fable 5.2 max:** reviews the highest-stakes core-wall specifications for hidden circularity or missed escapes.
4. **Honest Wiki Evidence Tagging (`[lean-direct]` vs. `[lean-helper]`):** Every curated Wiki entry distinguishes **`[lean-direct]`** (compiles directly against unmodified `statements_only` imports or a cross-family locked stub, passes non-vacuity/falsifiability + `#print axioms` clean) from **`[lean-helper]`** (compiles cleanly on standalone helper structures, with the prose/Python bridge audited cross-family).

---

## Completed Phases
- **Stage A (Phases 1–7 — Reverse-Engineering & Wiki Workbench v1–v2.1): COMPLETE.**
  - Blind Round 1, Cross-Pollinated Round 2, Fable R2 mining + final report (including Fable's smooth genus-1 $N=8$ counterexample `E_λ`), Round 3 audits of Pro/Sol external drops and JoseBrox's repo, and Wiki v1 → v2 → v2.1 construction (`wiki/PROTOCOL.md`, `00`–`11`, `tools/submit_inbox.py`, `tools/validate_wiki.py`, `tools/export_public.py`).
- **Stage B — Wave 1 & Wave 1B Local Relays (9/9: 3 Astra + 3 Carbon + 3 Fable): COMPLETE.**
  - **Front 1 (`front1_astra.md`, `front1_carbon.md`, `front1_fable.md`):** Beat $\frac{1}{2}\log 3$, pinned vertical rate to $[0.3857, 0.4270]$, proved `Theorem W` (`B15`) and `Proposition H` (horizontal-only $\|q\|_1=O(k)$ vs. vertical floor $1.12\times 10^{10}$), plus upgrades `U1–U3`.
  - **Front 2 (`front2_astra.md`, `front2_carbon.md`, `front2_fable.md`):** Proved complementary `RA23` curvature maps ($\tau$, $Q_{\wedge^2}$), wild $H^1$ negligibility, built zero-waste Frey–Hecke carrier (29 exact modular degrees), and proved **Theorem 5.1**: `abc` ($16\mid abc$) $\iff$ **`Axiom D`** ($m_f \le C_\varepsilon N^{2+\varepsilon}$).
  - **Front 3 (`front3_astra.md`, `front3_carbon.md`, `front3_fable.md`):** Proved $L(\chi_3)=J/R$, $J^2=PQR$, full 17-character Brauer–Hecke lattice (second minimal obstruction $\Xi=-\chi_3+\chi_{3'}+\chi_5$), denominator-free $\mathrm{SL}_3(\mathbb{Z}[\phi])$ lattice $V_0$, Galois rigidity (**Theorem 1.5**), and Countermodels `I'`, `III`, `IV` isolating **`Target-3C`**.
- **Stage B — Wave 1 Web-UI (8/8 Collected & Audited) + Wiki v3 Dual-Repo Sync: COMPLETE.**
  - Audited by Astra (`01–04`) and Carbon (`05–08`, closing $d=1$ plane octics over $\mathbb{C}$ via Orbit `61/72` / $j=432/7$ and repairing CM character lifting).
  - Merged into Wiki v3 (`wiki/pages/12-stage-b-plan-review.md`) and synced to both the private research repository and the leak-proof public export.
- **Stage B — Wave 2 + Wave 2B Web-UI (12/12 Collected & Audited) + Local Brief #1 (Astra): COMPLETE.**
  - **Carbon Audits (`W2-05..08` & `W2B-07..08`):** Closed compact surfaces $\kappa<2$ (incl. K3s) & log surfaces $\bar{\kappa}\in\{-\infty,1\}$; refuted Kawamata compact-to-punctured descent; solved `B13` sextic puzzle; verified real-descent $h(-p)\ge p^{1/C}/C$ & polynomial CM torsion under `ERH` (rescuing Step-3 degree doubling); upgraded 41-file DAG to **7 edges** (`Theorem R7: EffectiveSubspace => EffectiveRidout`); closed fixed bounded-class cubic transverse rows (12 symbolic dets + unlocalized $\mathbb{F}_3[t]$ Mahler `T03`); **rescued Fable's Brauer–Hecke `Target-3C`** by proving `W2B-08` dropped the Hecke-ratio hypothesis, strengthened Hecke-free refutation to prime-square-matched $F_{\gamma_0}(s)$, certified doubled $\widehat{W}_{12}$ ($\mathrm{SNF}=1^{144}$ with inert $\tau$) escaping $d^2=9$, and formulated **`Target-3D`**.
  - **Astra Audits (`W2-01..04`, `W2B-05`, `W2B-06`) & Local Brief #1:** Executed all 6 scripts & compiled all 5 Lean 4.34.1 blueprints; proved good-prime Eisenstein trace ideal $=8\mathbb{Z}$ ($k\ge 3$), $m_f = r_f$ across squarefree conductors, exact dyadic exponents $v_2(m_f)=2,7,9,13,13$ ($A=8..128$, odd part jumps to `45` at $k=7$ and `1239` at $k=9$), **proved structural separation at level 42** ($4$ vs. $1$ with identical elliptic curve & odd-prime lattices), certified $0.38638\le\rho^*<0.396712386$ & $v_3(q(\beta+3^s))=\min(s,120)$, verified $\mathrm{Sym}^n\chi_3$ monomiality & `W2-04`'s Frobenius-lift-without-denominator-bound counterfamily, and verified `W2B-05`'s `1/54` $\tau$-section & conductor-15 counterexample.

---

## Active Phase (Stage B — Wiki v4 Curation, Wave 3 Web-UI Slate & Surgical Fable Breakthrough Relay)
1. **Local Brief #1 Relay (Carbon — in progress):** Auditing Astra's `A=8..128` integral bases, resolving the $A=128$ odd-part `45` split & Fourier/homology gap, and proving separate upper bounds for oldforms, newform congruences, and 2-saturation.
2. **Wiki Curator Pass v4 (Astra 6.2 max):** Race-safe merge of the 5 validated Wave 1/2/2B inbox entries into `wiki/pages/` (leaving incoming Brief #1 Carbon entry untouched for v4.1), full `validate_wiki.py --math` + `export_public.py --push` dual-repo sync.
3. **Stage-B Wave 3 Web-UI Slate (8/8 Concurrent: 4 Pro + 4 Sol `Extra High`, co-framed from Fable + Carbon + Astra):**
   - `W3-01` (Pro cont. in `W2-01`): Integral Hecke separators controlling old/new gluing at $2$ and odd primes (`Axiom D` on infinite Frey subfamilies, confronting Brief #1's $4$ vs. $1$ separation & $k=7,9$ odd parts).
   - `W3-02` (Pro cont. in `W2-03`): **`Target-3D`** — Brauer–Hecke composite convolution $a_J = a_R * a_{\chi_3}$ ($J^2=PQR$) + prime second moment 1 retaining the $j=0$ augmentation mode on Astra's totally real $A_5$ quintic.
   - `W3-03` (New Pro + TAR): Moving / point-dependent cubic evaluation breaking `2.948` / `2.4325` toward `7/3` (and general cubics) while failing Mahler char-$3$ over $\mathbb{F}_3[t]$.
   - `W3-04` (New Pro + TAR): Global marked-determinant comparison on original Kummer endpoints + breaking `W2-04`'s Frobenius-lift counterfamily & Astra's $4$ vs. $1$ gluing separation.
   - `W3-05` (New Sol `Extra High` + TAR): Unconditional closure of the 6 rank-2 $E[7]$ orbits ($N=7$), $d=2$ plane octics $(7^2,1^4)^3$, and `LevelSeven` arithmetic height comparison (`ack 13`).
   - `W3-06` (New Sol `Extra High` + TAR): Proving `ErdosSzemeredi.ThreeSets` (`tower 9`) via High-Moment Decomposition (`HMD`) / `EffectiveSubspace` / `FueterPolya` ($3+6=9$).
   - `W3-07` (New Sol `Extra High` + TAR): Non-CM $g=1$ `TorsionConjecture` over totally imaginary $K\mathbb{Q}^{\mathrm{cm}}$ (confronting $X_\rho(5)$) + $g=2$ CM torsion & real-descent $h(-p)$.
   - `W3-08` (New Sol `Extra High` + TAR): Closing $\bar{\kappa}=0$ log surfaces (log-K3 / $\mathbb{P}^2\setminus\text{cubic}$) and modulo-$\Delta$ escape in `BombieriLangHeights` (`ack 21 (g+5)` vs `g+6`).
4. **Surgical Fable 5.2 max Breakthrough Relay (Unified Cross-Front Wall):** Confronting all three Wave 2 negative theorems simultaneously (`W2-04` Frobenius-lift without denominator bound, Astra Brief #1 $4$ vs. $1$ integral gluing separation, Carbon `W2B-08` $F_{\gamma_0}$ Hecke-free counterexample + `W2B-07` fixed-lattice obstruction) to construct the missing global integral-gluing / cross-index arithmetic invariant.
5. **Cross-Family Wave 3 Audit & Wiki v5:** Carbon audits ALL Wave 3 GPT Pro & Sol returns (plus spot-checks of key Wave 2 Pro theorems); Astra compiles Lean blueprints, audits Carbon/Fable, and curates Wiki v5 + dual-repo sync.
