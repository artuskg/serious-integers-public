# Master Research & Orchestration Plan — December 8, 2026 `statements_only.tar` Investigation

**Fixed Working Premise:** The 41 Lean 4 statement files in `statements_only/statements_only/` (7,424 lines; immutable archive SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`) represent a coherent, sound arithmetic framework. Our mission is to (1) map and formally verify in pinned **Lean `4.34.1` (`5045d005`) + Mathlib `v4.34.1` (`d13f23b7`)** the exact implication graph and concrete witnesses across all 41 files, (2) resolve the key independent geometric/arithmetic obstructions (including the Fermat septic $X_7$), and (3) reconstruct the single underlying mathematical object unifying the Diophantine, analytic, and geometric pillars—while ruthlessly testing and refuting weak candidates.

**Pure-Mathematical Filter Rule:** NEVER kill or down-weight a candidate mathematical architecture because of missing upstream Mathlib libraries, custom formalization effort, or timeline heuristics. **ONLY mathematical contradictions (*Widerspruch*), explicit counterexamples (*Gegenbeweis*), and proved obstructions count.**

**Read-Only Protected Source:** `statements_only/statements_only/` is strictly immutable and byte-verified against the source archive on every Gate-B audit.

---

## 1. Cross-Family Verification & Specification Integrity Architecture

To eliminate single-family blind spots and circular self-audits, every major theorem, computational certificate, and formal Lean `4.34.1` module obeys strict **cross-family separation** (`GPT` family ↔ `Claude` / `Gemini` families) and our **4-Layer + Gate-A v3 / Gate-B Protocol** (see `tools/spec_integrity_checklist.md` and `wiki/PROTOCOL.md`):

1. **Direct Archive Anchoring (`[lean-direct]` vs `[lean-helper]`):** Every formal implication or archive witness imports the exact unmodified `statements_only/statements_only/*.lean` modules and proves the verbatim archive `Statement` / structure type without local redefinitions or placeholder `.statement` dependencies.
2. **Gate A (v3) — Pre-Dispatch Concrete-Type Spec Lock:** No uncoupled abstract proxy structs for open conjectures; bind strictly to unmodified archive types or concrete Mathlib objects (`Polynomial ℤ`, `MvPolynomial`, `WeierstrassCurve ℚ`, `NumberField`, `Scheme`, `DirichletCharacter`, etc.), with companion non-vacuity and falsifiability theorems on any custom predicate.
3. **Gate B — Independent Cross-Family Kernel & Specification Audit:** Every committed Lean module is independently re-compiled unchanged on pinned Lean `4.34.1`, replayed through `leanchecker -v`, audited across 100% of stored declarations via `Lean.collectAxioms` plus direct term-walking (`0` `sorryAx`, `0` custom axioms, positive finite `maxHeartbeats`, positive `sorryAx` control), checked against fresh consumer type gates, and audited line-by-line against mathematical intent.
4. **Resumable Checkpointed Verification:** Every standalone Python/SymPy/FLINT/PARI verifier runs deterministically with staged checkpoints (`--stage`/`--resume`), strict per-stage wall-clock bounds (`< 30s` standard target), and zero destructive file ops.
5. **Dual-Repository Curation:** Validated findings enter `wiki/inbox/`, are curated into `wiki/pages/` + `wiki/ledger.jsonl` with `wiki/tools/validate_wiki.py --math` passing (`0` broken links, `0` privacy leaks), and are exported deterministically to the public repository via `tools/export_public.py`.

---

## 2. Strategic Reset & Weighted Fair-Share Scheduling (Wave 15R+)

Independent cross-family reviews (Carbon, Astra, Fable, Sol) identified that raw formalization and probe throughput had decoupled from **information gain** (discriminating between rival foundational hypotheses) and **explanatory power** (one construction forcing multiple independent phenomena). From Wave 15R onward, every major assignment explicitly names **two rival hypotheses**, what each predicts before execution, and what gets cut if a rival loses:

- **Core Rival Split (Tested, Not Assumed):**
  - **Rival 1 (Unified 3-Pillar Object):** One intrinsic mathematical object $\mathcal{O}(\mathbb{Z})$ underlies Diophantine (`SharpMordell`/`abc`/`BMY`), Analytic (`ERH`/`ArtinHolomorphy`/`Dedekind`), and Geometric (`Absolute Shtukas`) pillars.
  - **Rival 2 (Size Normalization / Positivity + Cousin Engines):** The "right definition" for Items 1–5 is a model-free arithmetic size/positivity normalization (`IsDisc` / valuative log-pluricanonical forms / Milnor–Wood positivity inequality), while Item 7 (`ERH` via Stepanov) and Item 6 (absolute shtukas) use separate cousin mechanisms.
- **Positivity vs. Conservation:** Waves 6–12 proved sharp *conservation* equalities (Test C carrying-index conservation, factorial covolume, exact $d\binom{m+1}{2}$ labelled-jet colength). Slope $1+\varepsilon$ and exponent $1/2$ require a **positivity/sign theorem** (analogous to Hodge index, Milnor–Wood, Schwarz–Yau, or Miyaoka–Yau) together with the size normalization that makes it true.
- **Four Active Foundational Lanes (`P0`) — Replacing Lane B Artifact:**
  - **Lane E (Blind Single-Pillar Reconstruction & Positive Control):** Physically isolated clean rooms (`T-Dioph` 9 files, `T-Anal` 2 files, `T-Geom` 4 files, `T-Control` 0 files; 26 bridge files withheld) with **Two-Stage Seal-Before-Clue**, blind pre-key equivalence adjudication, 5 pre-registered holdout keys, and a positive calibration control. Directly tests Rival 1 vs. Rival 2.
  - **Lane D (Intrinsic Diophantine Positivity, Wild `7/8` Lattice & Constant-Ladder Forensics):** (a) Prove/test the $\mathbb{C}(B)$ function-field analogue of `DiscMordell` with pair conductor via Milnor–Wood positivity without smuggling `abc`; (b) exploit our Gate-B certified **`7/8 ≠ 3/4`** wild defect on $y^2=x^3-x$ (`#82`) and `1/4` on $y^2=x^3+1$ at $3$ as genuine non-Swan base-field lattice data; (c) reverse-engineer the literal Ackermann/factorial constant ladders (`16` vs. `19`, depths `22–24`, `((r+3)!)^{160}`, $T_6$).
  - **Lane A (Fixed-Output-Type Lean Unification — Zero Prose Essays):** (a) Build one Lean `4.34.1` definition deriving `IsIntegralForm`, `IsLogarithmic`, `IsDivisorialForm`, and `smoothMultipliers` as instances (`predicates derived − primitives introduced > 0`); (b) test `WeilOfDiscs`/`DiscsOfWeil` on positive-genus multiples of $P=(-1,1)$ on $y^2=x^3-2x$ under $f=x^2/2$.
  - **Lane C (Single Class Conservation Theorem & $\mathbb{F}_q[t]$ Calibration):** (a) Prove or refute ONE class theorem that every prime-additive carrier has net margin $\le 0$ (unifying Test C, factorial covolume, and $d\binom{m+1}{2}$); (b) calibrate on $\mathbb{F}_q[t]$ with base Frobenius forbidden + test `Dedekind` join–meet functoriality $\operatorname{coker}(\pi^H\oplus\pi^{H'}\to\pi^{H\cap H'})$.
- **Non-Preemptive Weighted Fair-Share Priority System (`P0 > P1 > P2 > P3`) + Aging:**
  - **`P0` (Foundational discovery / rival-discriminating):** Guaranteed `≥ 60%` of scarce deep-reasoning capacity, `~50%` of formalization capacity, and `~70%` of high-throughput exploration capacity; `15m` latency SLA on the next freed slot (non-preemptive — never kill healthy running work).
  - **`P1` (High-value consolidation / flagship closures):** `~30%` share (e.g., `SharpMordell → AbcRationals`, weakest `IsExpansion` / parametric Schwarz lemma, sealing $X_7$ $d\le 6$, and deep cross-family audits of triaged breakthroughs). Un-audited `P0` discoveries age to `P0` after `2h`.
  - **`P2` (Essential verification, curation & timestamping hygiene):** Batched Gate-B sweeps (`≥ 3` modules), routine triage audits on overflow pools, and Wiki curation + 3-layer public timestamped exports (ages to `P1` at `≥ 12` inbox entries or `6h` elapsed so shared docs never drift stale).
  - **`P3` (Parked unless triggered by a transferable `P0` lemma):** `0%` compute — stops $X_7$ $d\ge 7$ / $X_5$ / $X_9$ / $X_{11}$ enumeration extensions, isolated generating-SCC scoreboard chasing (except exact-constant-match arrows), zero-attachment paraphrase holdouts (floor locked at `0/39`), and ad-hoc per-prime lift-cost variants.

---

## 3. Verified Milestones Completed (Stage A + Stage B Waves 1–11)

### A. Formal Lean `4.34.1` Graph Collapses & Concrete Archive Witnesses (`81` Tracked Modules; `79/79` `#1`–`#79` Gate-B Certified)
- **Irredundant Generating SCCs Reduced to `31` (Covering All 41 Archive Files):**
  - **`33 → 32` (`E09-Joint`, Module `#70`, Gate-B `#20` PASS):** Unconditional `W1011.badIndex` across all Kodaira types including wild $p=2,3$, proving `AbcInequalityFields.Statement → AbcInequalityRationals.Statement → SzpiroConjectureSharp.Statement`.
  - **`32 → 31` (`W11-01`, Module `#78`, Gate-B `#24` PASS, full 79-module replay):** Literal unconditional proof of `EffectiveSubspace.Statement → FueterPolyaExplicit.Statement` at the exact archive threshold starting at `421`.
  - **Partial / Structural Collapses Certified (Gate-B `#23` & `#24`):** Clause-level `SkolemPositivity → SkolemProblem` (`#73`), `ClassGroups` 3-of-10 equivalence & `PolynomialValues → PairingUnique ∧ NotOntoNat` (`#74`), `DedekindConjecture → ERH` splitting-field reduction (`#79`), and exact 2-lemma equivalence for unconditional `R8` (`MordellPlaneCurves → EffectiveMordell`, `#75`, tagged `QUALIFY`/`[derived]`).
- **First Concrete Kernel-Verified Archive Geometry Witnesses:**
  - **`BogomolovMiyaokaYau.GlobalModel` Inhabited (`#76`, Gate-B `#23` PASS):** `Wave11BMY277.globalModel277` unconditionally constructs the literal archive `GlobalModel` for `277.a.277.1`, proving all 5 `IsModel` fields, `genus = 2`, and `IsStable` (`U ⊓ W = 𝒳.basicOpen a`).
  - **First All-Degree Genus-2 `IsPointedCurve 2` / `FormsLe` / `HasUnitMass` / `HeightLe 2` (`#81`, committed, awaiting Gate-B):** Exact $\mathbb{Z}_{(p)}$-integrality at every prime including `2` and `277`, `FormsLe` at $\frac{m}{2}\log(9/\pi)$ (and $\log(7/\pi)$ at $m=2$), and `HeightLe 2 A (Real.log 8)` on `277.a.277.1`.

### B. Wall 2 ($X_7$ Fermat Septic) — Complete Degree $d \le 6$ Classification (Dual Independent Convergent Proofs, Cross-Family Verified)
Over $\overline{\mathbb{Q}}$ (and $\overline{\mathbb{F}}_{29, 71, 113}$), **every integral curve of degree $d \le 6$ on $X_7: X_0^7+X_1^7+X_2^7+X_3^7=0$** is completely classified:
- $d = 1$: `147` Fermat lines ($g=0$).
- $d \in \{2, 3, 5\}$: **zero** integral curves (`#72`, Gate-B `#22` PASS excludes all quintics & all 29/29 nontrivial monomial $S_4$ sextic symmetry strata + certifies airtight $\mathbb{Q}(\zeta_7)$ descent).
- $d = 4$: `343` smooth plane quartics ($g=3$, residual to three coplanar lines).
- $d = 6$ planar: pencils residual to one line ($g \in \{6, 8, 10\}$).
- $d = 6$ nonplanar: **EXACTLY `1,029` smooth genus-4 space sextics** $g \cdot C_s$ cut out by $e_2 = s e_1^2,\; e_3 = (2s-1)e_1^3$ with $7s^3 - 7s^2 + 1 = 0$ ($\sum X_i^7 = e_1^7(7s^3 - 7s^2 + 1)$, $\operatorname{disc} = 7^2$, splitting field $\mathbb{Q}(\zeta_7)^+$), projecting $7$-to-$1$ to `147` plane sextics each carrying `54` smooth $\mathbb{F}_{29}$-points. Zero singular or $g \in \{0,1,2,3\}$ space sextics exist.
- **Independent Convergence:** Proved via (1) characteristic-zero Picard/Néron–Severi lattice saturation ($\rho = 91$, independently **VERIFIED** cross-family, certifying index-`1` line saturation via conic pairings at `13` and recovering all `1,176` sextic vectors) and (2) an exhaustive `237,554,156`-divisor seventh-contact sieve over $\mathbb{F}_{29}$ (`588` survivors → `147` projections, every one with $\ge 54 > 30$ smooth $\mathbb{F}_{29}$-points; `#80`, currently in cross-family audit), with full Lean `4.34.1` kernel certification of the complete $d \le 6$ theorem underway (`#82`).

### C. Core Engine (`Wall 1`) Quantitative Results & Sharp Obstructions
- **Open Test `T1` Closed (`YES`) & Universal Ceiling `529 → 495`:** Certified complex disc $\mu^4 = 6751/2500$ ($\mu_{\mathbb{C}} \approx 1.2819 > (5/2)^{1/4}$) and real disc $\mu^4 = 13087/5000$ on $E_0: y^2 = x^3 - x$, pinning $h_{\mathrm{disc}}(E_0, O) \in [-0.929913, -0.768210]$ strictly separated from $h_{\mathrm{Fal}}$, alongside the Lean-certified `529`/`256`/`240` bounds, exact `5m ≤ 4k` rational threshold (`T2`), two-sided `HeightLe` bracket (`T3`), and `PointHeightDiagonal` → Frey `46 e^{2B_1}\operatorname{rad}(|abc|)^3` (`#77`, Gate-B `#24` PASS).
- **Test C Carrying-Index Conservation (`#71`, Gate-B `#21` PASS):** Proved $[L:L_c] = [K:K\cap L_c][f(L):f(L_c)]$ (refuting net positive carrying margin after rank loss, while verifying the `[1+i]` rank-loss witness $\log(1105/294)>0$).
- **Three-Pillar Common-Object Experiment:** Advanced candidate score to **`(2, 1, 2)`** using all Frobenius powers, while isolating the **sharp quadratic jet-colength wall** $d\binom{m+1}{2}$ per prime (and $\binom{m+1}{2}$ even for signed `5A − 5B` alone) as the exact obstruction blocking naive labelled-residue lifts.

---

## 4. Active Wave 15R+ Roadmap (Priority-Weighted Execution)

1. **`P0-1` — Lane E Blind Triangulation (`T-Dioph`, `T-Anal`, `T-Geom`, `T-Control` + Positive Calibration Control):**
   - Complete Stage-1 archive-only seals, release Stage-2 single-pillar clues, run blind pre-key equivalence adjudication + 5 pre-registered holdout keys, and calibrate key derivability via a positive control.
2. **`P0-2` — Lane D Diophantine Positivity & Constant Forensics (`Wave 15R` + Deep Proof):**
   - Test $\mathbb{C}(B)$ `DiscMordell` with pair conductor via Milnor–Wood positivity, explain the non-Swan base-field wild exponents (`7/8` on $y^2=x^3-x$, `5/4` on $y^2=x^3-2x$, `1/4` on $y^2=x^3+1$ at 3), and reverse-engineer the archive Ackermann/factorial constant ladders (`16/19`, `22–24`, `((r+3)!)^{160}`, $T_6$).
3. **`P0-3` — Lane A Fixed-Output-Type Lean Unification:**
   - Formalize one unified adelic pseudonorm deriving `IsIntegralForm`, `IsLogarithmic`, `IsDivisorialForm`, and `smoothMultipliers`, and test `WeilOfDiscs`/`DiscsOfWeil` on multiples of $P=(-1,1)$ on $y^2=x^3-2x$ under $f=x^2/2$.
4. **`P0-4` — Lane C Class Conservation Theorem & $\mathbb{F}_q[t]$ Calibration:**
   - Prove or refute the prime-additive carrier conservation theorem (`margin ≤ 0`), calibrate on $\mathbb{F}_q[t]$ without base Frobenius, and test `Dedekind` join–meet functoriality.
5. **`P1` — High-Value Consolidations:**
   - Complete `SharpMordell → AbcRationals` (measuring exact constant slack), consolidate remaining 4 `+4s` pairs (`{1, 2, 6, 7}`) around the weakest `IsExpansion` / parametric Schwarz lemma (`#87` & `#88` already closed Pairs 3 & 4 unconditionally and Gate-B #29 certified **`88/89`** modules!), and wrap $X_7$ $d\le 6$ (`#83`, dual cross-family verified) as a standalone publication-ready asset.
6. **`P2` — Aged Hygiene & Cryptographic Public Sync:**
   - Curate Wiki v16 once `≥ 12` inbox entries or `6h` accumulate and publish to the public mirror with automatic 3-layer cryptographic timestamping (RFC 3161 DigiCert/Sectigo + OpenTimestamps Bitcoin block-header proofs + Software Heritage).
