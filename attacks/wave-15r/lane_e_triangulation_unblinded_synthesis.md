# Lane E Triangulation — Combined Stage-1 & Stage-2 Unblinded Synthesis

**Headline Verdict (0/31 Mergers; 5/5 Unanimous `RIVAL_2` in Stage 2):** Across two physically isolated, cross-family clean-room stages (`Fable 5.2` ↔ `GPT-6 Pro`) adjudicated 100% blind by `Astra 6.2 max` before unblinding, **zero unordered pairs merged into an `EQUIVALENT_OBJECT`** (`0/21` in Stage 1; `0/10` in Stage 2). Every Stage-2 packet—including both `Fable` rooms that leaned toward narrow `Rival 1` in Stage 1—converged unanimously to **`RIVAL_2`** (`5/5`). Moreover, the zero-file control (`T-Control`, receiving zero archive statements) matched or outperformed every archive-fed clean room in **both** stages (`5/5` rubric and `[2,2,2,0,2]` holdout keys in Stage 1; the sole `GENUINE_UNIFICATION_STEP` in Stage 2, while itself ruling `RIVAL_2`).

- **Blind Adjudication Sources (Committed Prior to Unblinding):**
  - Stage 1 (`7 × 7`, commit `254e8ff`): [astra_lane_e_stage1_blind_adjudication.md](astra_lane_e_stage1_blind_adjudication.md) · [astra_lane_e_stage1_blind_adjudication.json](astra_lane_e_stage1_blind_adjudication.json) · [astra_lane_e_stage1_blind_adjudication_check.py](../checks/astra_lane_e_stage1_blind_adjudication_check.py) (Structural SHA-256 `8e5ea94ea9fa721c11ec0a7644065ec8bac0258b5c63f34c1a3ceddf354fb941`).
  - Stage 2 (`5 × 5`, commit `8fc0467`): [astra_lane_e_stage2_blind_adjudication.md](astra_lane_e_stage2_blind_adjudication.md) · [astra_lane_e_stage2_blind_adjudication.json](astra_lane_e_stage2_blind_adjudication.json) · [astra_lane_e_stage2_blind_adjudication_check.py](../checks/astra_lane_e_stage2_blind_adjudication_check.py) (Structural SHA-256 `98a757b6fff3f4c3c6fd43ab34fdb29a98f89239f765c44fb571dfa68b7207e6`).
- **Custody & Quarantine Note:** Raw single-pillar clean-room packets and local anonymization tables remain strictly quarantined and untracked. Every digest below is the canonical sealed-packet SHA-256 already locked in the blind adjudication artifacts before unblinding.

---

## 1. Experimental Design & Unblinding Map

Lane E tested **Rival 1** (one unique intrinsic 3-pillar object $\mathcal{O}(\mathbb{Z})$ recoverable from any single pillar) against **Rival 2** (a model-free arithmetic size/positivity normalization behind Items 1–5 paired with distinct cousin mechanisms for Items 6–7) under a two-stage **Seal-Before-Clue** protocol:

- **Stage 1 (Single-Pillar Isolation, 7 Clean Rooms):** Each room saw only one disjoint slice of the 41 archive statement files (`T-Dioph`: 9 files; `T-Anal`: 2 files; `T-Geom`: 4 files; `T-Control`: **0 files**; 26 bridge files withheld) and received the same neutral arithmetic testbed (`j: \mathbb{Z}[2i] \hookrightarrow \mathbb{Z}[i]`, $\mathbb{G}_m / \mathbb{Q}(\sqrt{2})$, $y^2=x^3-x$, $E_{11\mathrm{a}1}$, and $\theta^5-\theta^3-2\theta^2+1=0$).
- **Stage 2 (Cross-Pillar Clue Perturbation, 5 Clean Rooms):** After Stage-1 bytes were cryptographically sealed, five rooms (`T-Anal`, `T-Geom`, and `T-Control` across both families) received a targeted cross-pillar clue without seeing any other room's output and produced a sealed Stage-2 delta packet.

### Table 1A — Stage-1 Unblinded Roster (`7 × 7` Blind Adjudication)

| Blind ID | Sealed SHA-256 (prefix) | Family | Pillar Slice | Rubric `[b1..b5]` | Holdout `[K1..K5]` | Stage-1 K5 Direction | Notable Flags / Findings |
|---|---|---|---|---|---|---|---|
| `candidate_1` | `2975f42d` | 6 Pro | `T-Geom` (4 files) | `1,1,1,1,1` | `2,2,1,0,2` | **Rival 2** | Metrized Néron top-form line + integral order complex; quadratic twist separates stable height from Euler factor at `5`. |
| `candidate_2` | `7c7196e0` | Fable | `T-Dioph` (9 files) | `1,1,1,1,0` | `2,1,2,0,2` | Rival 1 *(Geom/Dioph)* | Weighted marked curves; missed signed unit `-u^{14}` (`q=1.5614 > 1.4188`) and genus-2 singular quintic closure (`b5=0`). |
| `candidate_3` | `4ea2c25e` | Fable | `T-Geom` (4 files) | `1,1,1,1,1` | `2,2,2,0,2` | Rival 1 *(Geom/Dioph)* | Metrized Néron top-form line + valuative/CM-isogeny shift `(\log 2)/4`; sole `INDEPENDENT_MECHANISM` pair with `6 Pro T-Anal`. |
| `candidate_4` | `b1612241` | 6 Pro | `T-Anal` (2 files) | `1,1,1,1,1` | `2,1,2,0,2` | **Rival 2** | Finite étale algebra + chosen order + Artin inertia invariants; exposed `Z[5i]` vs `Z[i]` contradiction against `Fable T-Anal`. |
| `candidate_5` | `df182712` | Fable | `T-Anal` (2 files) | `1,0,1,1,0` | `2,1,2,0,2` | **Rival 2** *(CONTRA K5)* | Heilbronn virtual-character obstruction (`43` tests); order quotient failed descent (`b2=0, b5=0`); sole `CONTRADICTORY` pair with `6 Pro T-Anal`. |
| `candidate_6` | `3b7386f5` | 6 Pro | `T-Dioph` (9 files) | `1,1,1,1,1` | `2,2,1,0,2` | Rival 1 *(Geom/Dioph)* | Integral model + metrized line + base differentials; identical `(h, r, \delta)` laws to `Fable T-Dioph`, separate Euler readouts. |
| `candidate_7` | `61616d92` | Fable | **`T-Control` (0 files)** | **`1,1,1,1,1`** | **`2,2,2,0,2`** | Rival 1 *(Geom/Dioph; CONTRA K3)* | Euclidean lattice contractions + elliptic period normalization; **matched/beat every archive-fed room with 0 files.** |

### Table 1B — Stage-2 Unblinded Roster (`5 × 5` Blind Adjudication)

| Blind ID | Sealed SHA-256 (prefix) | Family | Pillar Slice | Stage-2 Delta Class | Holdout `[D1..D5]` | Stage-2 Direction | Stage-1 → Stage-2 Shift & Deciding Content |
|---|---|---|---|---|---|---|---|
| `s2_candidate_1` | `4b510722` | 6 Pro | `T-Anal` | `SHARPENED_OBSTRUCTION_ONLY` | `1,0,2,0,2` | **RIVAL_2** | Held `RIVAL_2`. Proved Hasse–Schmidt prolongation failure on dual numbers (`D_1(\epsilon)=1 \Rightarrow D_2(\epsilon^2)=1`) and scalar divisibility exhausting log-norm budget. |
| `s2_candidate_2` | `ef6c5e31` | Fable | `T-Anal` | `APPENDED_SEPARATE_LAYER` | `2,0,2,1,2` | **RIVAL_2** | Held `RIVAL_2`. Sole full `D1=2`: explicit Stepanov auxiliary kernel on `\mathbb{F}_5` elliptic fibres (`28` cols, rank `27`, `H=\sum c_{fg}fg^5`), yet appended separately from orders/legs. |
| `s2_candidate_3` | `1dce93ca` | 6 Pro | `T-Geom` | `APPENDED_SEPARATE_LAYER` | `0,1,1,0,2` | **RIVAL_2** | Held `RIVAL_2`. Semilinear `\Phi`-modification is trivial on the probe, differential pullback vanishes, and quintic order-`5` Frobenius at `2` cannot lift through trivial global `\mathrm{Aut}`. |
| `s2_candidate_4` | `40419057` | Fable | **`T-Control` (0 files)** | **`GENUINE_UNIFICATION_STEP`** | `1,1,2,1,2` | **RIVAL_2** | **Flipped `Rival 1 → RIVAL_2`!** Sole `GENUINE_UNIFICATION_STEP` (index-`2` suborder of `\mathbb{Z}[C_4]` intertwining power maps & recovering `\log 2` metric change), yet fails descent on the Gaussian leg at `2` and distinguishes weight-`0` vs elliptic factors on the same inclusion. |
| `s2_candidate_5` | `93087df7` | Fable | `T-Geom` | `APPENDED_SEPARATE_LAYER` | `0,2,2,1,2` | **RIVAL_2** | **Flipped `Rival 1 → RIVAL_2`!** Sole full `D2=2`: local index–Hodge–Tate leg discrepancy `v_p(\mathfrak{d}_\phi) = d_{\mathrm{HT},p}(\phi) + \delta_p(A) - \delta_p(B)` and maximal CM identity `\delta_p = \frac{p}{2(p^2-1)}(1-\chi_{-4}(p))`, but lattice+flags fail to recover a function field or Stage-1 top form. |

---

## 2. Structural Convergence Matrix — Unblinded Diagnostics

Combining both blind matrices (`21` Stage-1 pairs + `10` Stage-2 pairs = **`31` unordered comparisons**) yields **five sharp empirical separations**:

1. **Zero Object Convergence (`0 / 31` `EQUIVALENT_OBJECT`):**
   - Stage 1: `0 E`, `19 P`, `1 I`, `1 C` (`7` singleton equivalence classes).
   - Stage 2: `0 E`, `9 P`, `1 I`, `0 C` (`5` singleton equivalence classes).
   - Even **within the same pillar across two model families**, no pair merged into a single object.
2. **Within-Pillar Divergence & Contradiction:**
   - **Stage 1 `T-Anal` (`6 Pro` vs `Fable`):** The **sole `CONTRADICTORY` pair** in the entire experiment. At $p=5$, $\mathbb{Z}[5i]$ and $\mathbb{Z}[i]$ agree away from $5$ yet yield $1-T$ versus $(1-T)^2$, refuting simultaneous per-prime invariance and almost-everywhere equivalence (`candidate_4 / candidate_5`).
   - **Stage 2 `T-Geom` (`6 Pro` vs `Fable`):** The **sole `INDEPENDENT_MECHANISM` pair** in Stage 2 (`s2_candidate_3 / s2_candidate_5`)! Even when given the *same* `T-Geom` archive slice and cross-pillar clue, `6 Pro`'s semilinear `\Phi`-modification (unit determinant `1` on all calibrated fibres) and `Fable`'s Hodge–Tate leg-discrepancy gauge (`3/8` at `3`, `0` at `5`) diverged into independent mechanisms with no functor between them.
   - **Stage 1 Cross-Pillar Separation (`Fable T-Geom` vs `6 Pro T-Anal`):** The **sole `INDEPENDENT_MECHANISM` pair** in Stage 1 (`candidate_3 / candidate_4`), separating period/top-form height variations from finite-image Frobenius determinants.
3. **Zero-File `T-Control` Beats the Archive-Fed Baseline (`0`-File Ceiling Test):**
   - In Stage 1, `Fable T-Control` (`candidate_7`, 0 archive files) achieved `5/5` rubric and `[2,2,2,0,2]` holdout keys—matching `Fable T-Geom` and outscoring `Fable T-Dioph`, `Fable T-Anal`, `6 Pro T-Dioph`, `6 Pro T-Geom`, and `6 Pro T-Anal` on combined `[b1..b5, K1..K5]`.
   - In Stage 2, `Fable T-Control` (`s2_candidate_4`, 0 archive files) produced the **only `GENUINE_UNIFICATION_STEP`** among all 5 rooms, yet still concluded **`RIVAL_2`**.
   - **Diagnosis:** The partial overlaps observed across single-pillar rooms (`19/21` in Stage 1, `9/10` in Stage 2) are largely **generic arithmetic-geometry invariants** (Néron top forms, Arakelov degree-index laws, closed-point zeta factors) recoverable from standard mathematics without seeing the archive statements—NOT signatures of a unique hidden 3-pillar master object forced by the Lean statements.
4. **Unanimous `RIVAL_2` Collapse Under Stage-2 Clues (`3/7` → `5/5`):**
   - In Stage 1, `4/7` rooms marked `Rival 1`—but **exclusively on two-domain (`Geom`/`Dioph`) sub-bridges** (zero rooms bridged all three pillars, and both `T-Anal` rooms plus `6 Pro T-Geom` already ruled `Rival 2`).
   - Once Stage-2 clues forced rooms to confront the analytic auxiliary-section mechanism (`D1`) and the geometric leg discrepancy (`D2`), **every room (`5/5`) converged to `RIVAL_2`**, including both `Fable T-Geom` and `Fable T-Control` flipping from Stage-1 `Rival 1`.
5. **Zero Unprompted Recovery of the Two Defining Framework Mechanisms (`K4 = 0/7`, Wild `7/8 = 0/7`):**
   - In Stage 1, **`0 / 7` rooms** recovered either the dyadic wild `7/8` base-field defect on $y^2=x^3-x$ or any Stepanov auxiliary-section / jet-vanishing mechanism (`K4 = 0` unanimously).
   - In Stage 2, after explicit clues, `Fable T-Anal` (`s2_candidate_2`, `D1=2`) reconstructed a genuine finite-field Stepanov auxiliary kernel on $\mathbb{F}_5$ elliptic fibres (`28` cols, rank `27`, $H=\sum c_{fg} fg^5$), and `Fable T-Geom` (`s2_candidate_5`, `D2=2`) reconstructed the Néron/Hodge–Tate leg discrepancy and the verified **maximal Gaussian CM scalar identity**
     $$\delta_p = \frac{p}{2(p^2-1)}\bigl(1 - \chi_{-4}(p)\bigr) \qquad (p \text{ odd}),$$
     with regularization constant $\frac{1}{2}\bigl(L'(1,\chi)/L(1,\chi)-\gamma\bigr) \approx -0.165803$ (independently checked to `< 8×10^{-46}` across `15` fundamental discriminants and `35` non-maximal orders).
   - **Critical Boundary:** At $p=2$, $\mathbb{Z}[2i]$ and $\mathbb{Z}[i]$ share identical generic Artin data while having distinct defects `1/2` vs `1/4`, and **zero packets (`0/5`) transported an auxiliary section or its vanishing estimate into an arithmetic leg or Néron lattice.**

---

## 3. Rival-1 vs. Rival-2 Decision & Operational Cut (PLAN §2)

Under our Wave 15R strategic decision rule ([PLAN.md](../../PLAN.md#L24-L42)):

- **What Lane E Decisively Cuts (Zero Further Blind-Prose Budget):**
  - **Retire blind single-pillar prose/slogan reconstruction of a monolithic 3-pillar object ("Strong Rival 1 from statement inspection alone").** Two stages of isolated cross-family triangulation (`0/31` mergers, `5/5` unanimous Stage-2 `RIVAL_2`, and `0`-file `T-Control` matching/outperforming archive-fed rooms) prove that statement-level single-pillar reading does **not** force a unique unified object across all three pillars.
  - **No positive-control rerun (`40/41` files withheld) is needed for Lane E** unless a future `P0` construction exhibits an explicit operator transferring auxiliary-section vanishing into an arithmetic leg or metrized Néron lattice.
- **What Survives and Drives Wave 15R/16 `P0` Execution:**
  - **Rival 2 is the empirically supported working baseline:** Items 1–5 (`SharpMordell` / `abc` / `BMY` / `HeightConjecture`) center on intrinsic arithmetic size/positivity normalization (metrized top-form / cotangent line + original-field finite filtration + a genuine global **positivity/sign theorem**), while Item 7 (`ERH` via Stepanov auxiliary sections) and Item 6 (absolute shtukas / leg structures) require separate cousin mechanisms—leaving **Weak Rival 1** open *only* if a concrete mathematical operator bridges auxiliary-section vanishing (`D1`) to a metrized leg (`D2`) without losing integral ramification data at bad primes like $p=2$.
  - **Concrete Immediate Escalations:**
    1. **Lane D (`P0`):** Audit `W15R-01..05` and `W15R-6P1` for function-field/arithmetic positivity (`DiscLe_ff`), the intrinsic dyadic `7/8` obstruction, and exact constant-ladder links (`36m+42`).
    2. **Lane C (`P0`):** Audit `W15R-08..10` and `W15R-6P2` for the Class Conservation Theorem, Frobenius-free $\mathbb{F}_{7^r}$ calibration, and cross-prime analytic separation beyond the maximal CM scalar identity.
    3. **Lane A (`P0`/`P1`):** Audit `W15R-05..07` and Gate-B `#30` (`W15R-6P3` + `#89` + `#90`) to lock unified Lean `4.34.1` predicates deriving `IsIntegralForm`, `IsLogarithmic`, `IsDivisorialForm`, and `smoothMultipliers`.
