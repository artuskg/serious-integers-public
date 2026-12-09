# Stage-B Wave 3 · New Sol `Extra High` Campaign `W3-08` (+ `statements_only.tar`): Closing $\bar{\kappa}=0$ Log Surfaces (Log-K3 / $\mathbb{P}^2 \setminus \text{Cubic}$ / Non-Fibered Affine Surfaces), Calabi–Yau 3-Folds, & `BombieriLangHeights` / `LogarithmicHyperbolic` Alignment

**Attached Archive:** `statements_only.tar` (inspect `BombieriLangHeights.lean`, `LogarithmicHyperbolic.lean`, `HyperbolicVarieties.lean`, `EffectiveLang.lean`, `VojtaConjecture.lean`, `SharpMordellConjecture.lean`).
**Operating Context & Filter Rule:** Assume all 41 archived Lean statements are mathematically sound. Strictly enforce the **Pure-Mathematical Filter Rule**: only mathematical proofs, exact computations, explicit counterexamples, and proved obstructions count.

---

## Verified Wave 1–2 Baseline (Already Proved — Do NOT Re-Derive, Build Directly On Top!)

Independent audits of `BombieriLangHeights.lean` established:
1. **Witness Degree & Marked Zero-Distance Equivalence (`B20`):** `Site.Size H => deg W <= H^(M-n)` (rigorous via Fulton's refined Bézout); `Theorem MD`: $\sigma(y) \in \overline{\mathcal{Z}(U)}^{\mathrm{Zar},k}$ is necessary and sufficient for `HyperbolicModulo(X, Δ)` contradiction with zero dependence on $\deg h, \|h\|_1$; `Theorem IF`: dominant morphisms with dense $\overline{\mathcal{Z}(U_b)}^{\mathrm{Zar}} = U_b$ fibers force $\overline{\mathcal{Z}(U)}^{\mathrm{Zar}} = U$ (completely closing the special-fiber problem, validated by $U = (C_{g\ge 2}\times\mathbb{C}^*)\setminus\{(c_0,1)\}$ where $\mathcal{E}(U)\subsetneq\mathcal{Z}(U)=U$).
2. **ALL Compact Surfaces $\kappa < 2$ (incl. K3s) & Log Surfaces $\bar{\kappa}\in\{-\infty, 1\}$ CLOSED (`Theorem S2`):** Compact $\kappa < 2$ closed unconditionally via Enriques–Kodaira + Chen–Gounelas–Liedtke (2022, infinitely many rational curves on every complex projective K3); log surfaces with $\bar{\kappa} = -\infty$ (log-uniruled) and $\bar{\kappa} = 1$ (log-Iitaka general fiber $E$ or $\mathbb{C}^*$) closed unconditionally!
3. **Kawamata-Cover Compact-to-Punctured Shortcut REFUTED (`B21`):** Both boundary-only ramified covers ($\kappa(\widetilde{X})=-\infty$ when $D$ is big and $K_X+D$ not big) and compact-to-punctured Kobayashi descent ($\Pi(z,w)=(\frac{(z^2+1)^2}{4z^2}, w^2)$ has $d_{\widetilde{X}}\equiv 0$ yet $d_U > 0$) are refuted!
4. **Exact Budget Reconciliation:** Projective `ack 21 (g+6)` vs. logarithmic `ack 21 (g+5)` reconciled via `[y : θy]` level-19 Bézout recursion (`3g + A_20(g+6) << A_21(g+4)`), and `LogGeneral X B e` proved equivalent to $\bar{\kappa}(W_\tau\setminus D) = \dim W_\tau$ even for codimension $\ge 2$ boundary ideals.
5. **Exact Remaining Open Frontier:** (a) **$\bar{\kappa}(U) = 0$ log surfaces** (especially those WITHOUT any $\mathbb{A}^1$- or $\mathbb{C}^*$-fibration, e.g., affine K3 / log-K3 complements of smooth plane cubics or conic+line or nodal/cuspidal cubics or blown-up $\mathbb{P}^2$ minus anticanonical cycles!); (b) **$\dim \ge 3$ non-(log-)general-type witnesses** (Calabi–Yau 3-folds, log-CY 3-folds); and (c) exact cross-file alignment of `BombieriLangHeights.lean` with `LogarithmicHyperbolic.lean`, `HyperbolicVarieties.lean`, and `EffectiveLang.lean`!

---

## Wave 3 Open Frontier Tasks (Aim for Complete Classification Proof + Cross-File Archive Audit)

### Part A — Complete Resolution of ALL $\bar{\kappa}(U) = 0$ Log Surfaces (`Theorem S2-Log0`)
Use the Fujita–Iitaka–Miyanishi–Tsunoda classification of smooth quasi-projective surfaces $U = X \setminus D$ with logarithmic Kodaira dimension $\bar{\kappa}(U) = 0$:
1. Partition ALL minimal models of $\bar{\kappa}(U) = 0$ log surfaces cleanly into exact structural classes:
   - **Class 1 (Empty boundary $D = \varnothing$, compact $\kappa = 0$):** Abelian, bielliptic, K3, Enriques — ALREADY CLOSED by `Theorem S2`!
   - **Class 2 (Half-point / parabolic / $\mathbb{C}^*$-fibered or $H^0$-elliptic-pencil log surfaces):** e.g., $E\times\mathbb{C}^*$, $\mathbb{P}^2 \setminus (\text{nodal or cuspidal cubic})$, $\mathbb{P}^2 \setminus (\text{conic}+\text{line})$, $\mathbb{P}^2 \setminus 3\text{ lines}$, toric/cluster/Looijenga pairs $(X, D)$ with a $\mathbb{C}^*$-fibration or anticanonical rational/elliptic pencil — prove $\overline{\mathcal{Z}(U)}^{\mathrm{Zar}} = U$ directly via `Theorem IF` + explicit entire curves!
   - **Class 3 (The HARD Case — $\bar{\kappa}(U) = 0$ log-K3 / log-Enriques surfaces WITH NO $\mathbb{A}^1$- or $\mathbb{C}^*$-fibration, specifically $\mathbb{P}^2 \setminus C_{\mathrm{smooth\ cubic}}$ and its blow-ups/covers!):**
     - On $U = \mathbb{P}^2 \setminus C_3$ ($C_3$ a smooth elliptic cubic): prove explicitly that $\overline{\mathcal{E}(U)}^{\mathrm{Zar}} = U$! (E.g., via the **9 flex tangents** $L_i$ meeting $C_3$ at a single point $3P_i \implies L_i\setminus C_3 \simeq \mathbb{A}^1$, PLUS every tangent line at $P\in C_3$ meets $C_3$ at $2P+Q$ giving $L_P\setminus C_3 \simeq \mathbb{C}^*$ — wait: tangent lines sweep ALL of $\mathbb{P}^2 \setminus C_3$! Check this carefully: through EVERY point $p \in \mathbb{P}^2 \setminus C_3$ there are 6 tangent lines to $C_3$, each meeting $C_3$ in $\le 2$ points, hence **EVERY SINGLE POINT $p \in \mathbb{P}^2 \setminus C_3$ lies on a $\mathbb{C}^*$ (or $\mathbb{A}^1$) contained in $U$**, giving $\mathcal{E}(U) = \mathcal{Z}(U) = U$!).
     - Now test **EVERY** remaining Fujita–Kojima–Miyanishi minimal $\bar{\kappa}=0$ log surface (including $X$ a rational/del Pezzo surface with $D \in |-K_X|$ smooth elliptic or cycle of rational curves, $\mathrm{Pic}$-rank-1 log-Enriques / Kojima surfaces $O(4,1)$, $H[-1,0,-1]$, etc. where NO $\mathbb{C}^*$-fibration exists and tangent lines don't trivially apply!): does **Chen–Zhu / Chen–Gounelas–Liedtke / Buzzard–Lu (2000, algebraic curves on log-K3 surfaces!)** prove $\overline{\mathcal{E}(U)}^{\mathrm{Zar}} = U$ (or $\overline{\mathcal{Z}(U)}^{\mathrm{Zar}} = U$) for **ALL** $\bar{\kappa}(U) = 0$ log surfaces unconditionally?!
     - Cite and verify EVERY case in the Fujita–Kojima classification (identifying precisely any single remaining open subcase, e.g., smooth anticanonical elliptic curve $D \in |-K_X|$ on a general degree-1 del Pezzo surface or blown-up $\mathbb{P}^2$ at 9 points, and checking Buzzard–Lu's explicit entire-curve construction on $\mathbb{P}^2$ blown up at $\le 8$ points minus smooth cubic!).

### Part B — Dimension $\ge 3$ Stress Test: Calabi–Yau 3-Folds & Log-CY 3-Folds
Analyze what happens to `BombieriLangHeights.lean` when $\dim W = 3$ and $\kappa(W) = 0$ (e.g., a smooth quintic threefold $W_5 \subset \mathbb{P}^4$, or a rigid Calabi–Yau 3-fold, or $\mathbb{P}^3 \setminus S_4$ for a smooth quartic K3 surface $S_4$):
- On a very general quintic 3-fold $W_5 \subset \mathbb{P}^4$, is $\overline{\mathcal{E}(W_5)}^{\mathrm{Zar}} = W_5$ known unconditionally (Clemens conjecture vs. infinitely many rational/elliptic curves, or Brody hyperbolicity conjectures)?
- **Critical Forensic Question:** Since `BombieriLangHeights.lean` asserts `HyperbolicModulo => Special` for ALL dimensions $M$, if $\overline{\mathcal{Z}(W)}^{\mathrm{Zar}} = W$ is OPEN for general Calabi–Yau 3-folds, **how does `BombieriLangHeights.lean` prove `ProjectiveHeights.Hyperbolic` from `ProjectiveHeights.Special` (or vice versa) WITHOUT needing Lang's conjecture $\kappa < \dim \implies \overline{\mathcal{Z}(W)}=W$ in dimension $\ge 3$?** Test BOTH directions carefully against the exact Lean statements in `BombieriLangHeights.lean`, `HyperbolicVarieties.lean`, `LogarithmicHyperbolic.lean`, and `EffectiveLang.lean`!

### Part C — Exact Cross-File Audit of the 4 Hyperbolic / Lang Files in `statements_only.tar`
Inspect ALL FOUR files in `statements_only.tar`:
- `BombieriLangHeights.lean`
- `LogarithmicHyperbolic.lean`
- `HyperbolicVarieties.lean`
- `EffectiveLang.lean`
Determine exact structural/logical implications (candidate new edges for our 7-edge 41-file DAG!), compare their exact hyperbolicity predicates (`HyperbolicModulo`, `IsDisc`, Brody vs. Kobayashi disc chains, exceptional locus $\Delta$), and compare their exact Ackermann / tower constants!

### Part D — Standalone Verification Script
Produce and run a clean Python/SymPy script `verify_w3_08_log_k3_hyperbolic.py` (with `w3_08_results.json`) certifying:
- Explicit parametrization of the 6 tangent lines through a general point of $\mathbb{P}^2 \setminus C_3$ (verifying each meets $C_3$ in $\le 2$ points $\implies \mathbb{C}^* \subset U$), plus explicit elliptic-pencil / $\mathbb{C}^*$-curve witnesses on del Pezzo blow-ups of $\mathbb{P}^2$ at $1,\dots,8$ points minus smooth anticanonical $D \in |-K_X|$ (verifying intersection numbers $C \cdot D \in \{1, 2\}$!),
- Exact verification of all Kojima / Fujita $\bar{\kappa}=0$ boundary-intersection matrices, and
- Exact AST/declaration/Ackermann-constant cross-audit of `BombieriLangHeights.lean`, `LogarithmicHyperbolic.lean`, `HyperbolicVarieties.lean`, and `EffectiveLang.lean` with `assert`s enabled!
