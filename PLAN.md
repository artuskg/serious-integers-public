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

## 2. Strategic Reframing (Wave 11 Full Hindsight Re-Reviews)

Two independent full-corpus hindsight re-reviews (covering all 41 archive files, Waves 1–10, all raw rollouts, and Wiki v14) identified a critical blind spot and locked our methodological pivot for Wave 12+:

- **The November-Anchoring Blind Spot:** Waves 7–10 over-focused on patching the November single-prime Frobenius/determinant mechanism (proving sharp obstructions: linear lift-cost law $m \asymp \sqrt{x}$, height-1 blindness, non-CM height-$\ge 2$ Frobenius-leg failure, Test C carrying-index conservation $[L:L_c] = [K:K\cap L_c][f(L):f(L_c)]$, and the sharp quadratic jet-colength obstruction $d\binom{m+1}{2}$ per prime).
- **The Untouched `Arithmetic.SmoothCurve` Half:** The archive's sharpest Diophantine machinery lives in `SharpMordellConjecture.lean` (`IsDisc`, `IsIntegralForm`, `FormsLe`, `HasUnitMass`, `HeightLe`, `IsLogarithmic`, `CanonicalLe`, `IsPsiHeight`, `PsiFibre`, `WeilOfDiscs`, `DiscsOfWeil`, `DiscIsPsi`, `Pair.DiscLe`/`DiscMordell`) and `BogomolovMiyaokaYau.lean` (`GlobalModel`, `IsStable`, reciprocal node-thickness weight $\rho_g$). All seven printed `Disc → Forms (+4s)` comparisons have verified paper deductions, and Bost–Chambert-Loir capacitary metrics on the adelically metrized cotangent ($\Psi$-)line naturally bridge the Diophantine side.
- **The Three-Pillar Unification Filter:** Any serious candidate for the single underlying mathematical object $\mathcal{O}(\mathbb{Z})$ must simultaneously engage all three pillars without ad-hoc patching:
  1. **Diophantine:** `IsDisc` / `SmoothCurve` / `DiscIsPsi` / `Pair.DiscLe` → `abc` (slope $1+\varepsilon$), sharp Mordell, `BMY` $\rho_g(s)$.
  2. **Analytic:** The second, lasting Stepanov-style proof of GRH at the $\sqrt{x}$ scale (`ArtinHolomorphy` $\det(1-zA)$, `ERH`, `DedekindConjecture` compositum identity; covering `11a1` and `41959²` $A_5$).
  3. **Geometric:** Absolute shtukas (two distinct-prime modifications commuting with base change) and the stable-model / unlikely-intersection geometry (`HeightConjecture`, `LangSilvermanConjecture`, `ZilberPink*`).
- **The Wall 2 Triangulation Principle:** On the Fermat septic $X_7$, decisive progress did not come from optimizing one narrow method, but from **independent convergence of two completely different mathematical representations** (an arithmetic $\mathbb{F}_{29}$ contact-divisor sieve and a characteristic-zero Picard-lattice classification arriving at the exact same `1,029` smooth genus-4 space sextics and `147` plane projections). Wave 12 applies this exact triangulation principle to the Core Engine via blind, physically isolated single-pillar reconstructions.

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

## 4. Active Wave 12+ Roadmap

1. **Blind Three-Pillar Triangulation Experiment (Core Engine Flagship):**
   - Run **3 physically isolated, zero-leakage clean-room reconstructions** (`T-Dioph` `9` files, `T-Anal` `2` files, `T-Geom` `4` files; **`26` bridge/leakage-trap files held out from all three**), using a **Two-Stage "Seal Before Clue" protocol** (archive-only seal first; then minimal single-pillar quote for `T-Anal` and `T-Geom` only, zero cross-pillar awareness, zero `grh-lean` code, zero narrative priming) plus a **matched zero-TAR prior control** (and optional cross-family mirror).
   - Enforce a **3-Part / 5-Tuple Quantitative Contract** (typed construction + presentation equivalence, derived invariant + explicit self-obstruction, and frozen finite calculation on $\mathbb{Z}[2i] \hookrightarrow \mathbb{Z}[i] \pmod{2,3,5}$ plus neutral arithmetic testbeds).
   - Conduct **two-step blind cross-family adjudication**: judge anonymized structural equivalence FIRST, then score against **5 pre-registered blind holdout keys** (`BMY` reciprocal node thickness $\rho_g$, `IsDisc`/`DiscIsPsi`, `DedekindConjecture` compositum factor $(1-T)^{-2}$ at $p=71$, `TorsionConjecture` CM quantifier order, and `AbcInequalityRelative` + `BombieriLangHeights.IsLogForm` $\det(D_j u_i/u_i)$).
2. **Complete `Arithmetic.SmoothCurve` & Frobenius-Free `Disc → Forms` Formalization:**
   - Formalize `DiscHeightAt → HeightWith (+4s)`, test `Pair.DiscLe`/`DiscMordell` genus-0 `abc` (including $a=1, b=N$ and Bost–Chambert-Loir capacitary metrics), and audit the 16-probe Wave 12 Frobenius-free + $X_7$ $d=7$ pure-math swarm (including its blind clean-room holdout `W12-P09`).
3. **Next Graph Collapses (`31 → 30 → 29` Generating SCCs):**
   - Pre-flight and formally close the highest-ROI multi-premise / single-premise arrows (`E10-Joint+`, `W12-L1`/`W12-L2`) directly against unmodified `statements_only/` imports with full Gate-B cross-family replay.
4. **Wall 2 ($X_7$) Complete Closure & Publication Readiness:**
   - Complete cross-family Gate-B certification of `#80` (Astra $\mathbb{F}_{29}$ sieve), `#81` (`277.a` genus-2 `FormsLe`), and `#82` (`Wave12_Wall2_X7_Complete_Degree6_Classification.lean`), verify literature novelty for the `1,029` smooth genus-4 space sextics classification, and extend Picard-lattice / specialization attacks to degree $d = 7$.
5. **Wiki v15+ Curation & Public Synchronization:**
   - Curate Wave 11–12 validated inbox batches (`rows 98–113+`), refresh `README.md` and `STATUS.md`, run `validate_wiki.py --math` (`0` errors, `0` leaks), and publish cleanly to both private and public repositories.
