# Stage-B Wave 4 · New Sol `Extra High` Campaign `W4-08` (+ `statements_only.tar`): Complete 41-File Unaudited Cluster Audit (`Skolem`, `ZilberPink`, `Szpiro`, `Dedekind`, `UniformMordell`, `ClassGroups`), Hunting 8th–14th Full-File DAG Edges & `ErdosSzemeredi` `PMCD` Escape

**Attached Archive:** `statements_only.tar` (all 41 Lean 4 statement files, 7,424 lines).
**Operating Context & Filter Rule:** Assume all 41 archived Lean statements are mathematically sound. Strictly enforce the **Pure-Mathematical Filter Rule**: only mathematical proofs, exact computations, explicit counterexamples, and proved obstructions count.

---

## Verified Wave 1–3 Baseline (Exact Certified 41-File DAG So Far!)

Our certified full-file dependency DAG on the 41 files currently contains:
- **7 certified 1-source full-file implications (`R1`–`R7`):** leaving `34` graph-minimal source files;
- **1 certified 2-source directed hyperedge (`W3-08` + Carbon):** `BombieriLangHeights.Statement ∧ BombieriLangConjecture.Statement ⇒ BombieriLangHypersurface.Statement`;
- **2 certified restricted/partial implications:** `EffectiveSubspace ⇒ polynomial-exponent abc` (`Fable Theorem 1.1` + Astra PASS) and `EffectiveSubspace ⇒ all-cubics Roth` (`W3-03` + Carbon upgrade, $E_1 \to E_1$);
- **1 certified non-implication:** Direct `VojtaConjecture ⇒ AbcInequalityRelative` fails on both constant envelope ($T_5 \gg T_3$) and `AllDegrees` (`W3-04` + Carbon + Astra Lean proof).

**EXACT LIST OF HIGH-PRIORITY UNAUDITED REAL FILES IN `statements_only/statements_only/`:**
`SkolemProblem.lean`, `SkolemPositivity.lean`, `ZilberPinkConjecture.lean`, `ZilberPinkHeights.lean`, `SzpiroConjecture.lean`, `SzpiroConjectureSharp.lean`, `DedekindConjecture.lean`, `BogomolovMiyaokaYau.lean`, `EffectiveFaltings.lean`, `EffectiveMordell.lean`, `EffectiveMordellSharp.lean`, `EffectiveShafarevich.lean`, `ShafarevichVarieties.lean`, `HeightConjecture.lean`, `LangSilvermanConjecture.lean`, `PolynomialValues.lean`, `MordellPlaneCurves.lean`, `UniformMordellCount.lean`, `UniformMordellCountSharp.lean`, `ClassGroupsAndFields.lean`, `FueterPolyaExplicit.lean`, `AbcInequalityFields.lean`.

---

## Wave 4 Open Frontier Tasks (Aim for Exhaustive Exact Archive Audit + New Certified DAG Edges!)

### Part A — Hunting ALL Remaining Full-File DAG Implications Across the Unaudited 41-File Clusters
Inspect every listed file verbatim in `statements_only.tar` and **rigorously PROVE or DISPROVE (with exact constant/quantifier witnesses!)** each candidate full-file implication:
1. **Reciprocity / $L$-Function Cluster:**
   - `ArtinHolomorphy.Statement ⇒ DedekindConjecture.Statement`? (Check exact number-field quantifiers, non-normal extensions, Galois closure decomposition $\zeta_L / \zeta_K = \prod L(s, \rho)^{m_\rho}$!)
2. **Skolem Cluster:**
   - `SkolemPositivity.Statement ⇒ SkolemProblem.Statement` (or vice versa)?
   - `EffectiveSubspace.Statement` or `EffectiveFaltingsCosets.Statement` $\stackrel{?}{\Longrightarrow}$ `SkolemProblem.Statement` / `SkolemPositivity.Statement`? (Check exact order/height/tower bounds — remember classical Skolem–Mahler–Lech is ineffective, while `SkolemProblem.lean` is effective!)
3. **Szpiro / Height / Lang–Silverman / BMY / Abc Cluster:**
   - `AbcInequalityRationals.Statement ⇔ SzpiroConjecture.Statement` vs. `SzpiroConjectureSharp.Statement`? (Check exact exponents, $16\mid abc$ vs. general minimal discriminant $\Delta_E$, and exact tower constants!)
   - `AbcInequalityRelative.Statement ⇒ AbcInequalityFields.Statement` vs. `HeightConjecture.Statement` vs. `LangSilvermanConjecture.Statement`?
   - `BogomolovMiyaokaYau.lean`: inspect its exact statement & constants — is it arithmetic (Vojta/Arakelov BMY) or geometric, and how does it connect to `VojtaConjecture.lean` or `AbcInequalityRelative.lean`?
4. **Mordell / Faltings / Shafarevich / Zilber–Pink Cluster:**
   - `EffectiveMordellSharp.Statement ⇒ EffectiveMordell.Statement`? `UniformMordellCountSharp.Statement ⇒ UniformMordellCount.Statement`? `SharpMordellConjecture.Statement ⇒ MordellPlaneCurves.Statement`?
   - `EffectiveFaltings.Statement ⇒ EffectiveMordell.Statement`? `ShafarevichVarieties.Statement ⇒ EffectiveShafarevich.Statement`?
   - `ZilberPinkHeights.Statement ⇒ ZilberPinkConjecture.Statement` (and compare its exact constant tower to `EffectiveFaltingsCosets.lean` and `BombieriLangHeights.lean`!)?
   - `ClassGroupsAndFields.lean` and `PolynomialValues.lean`: check their exact constants (`5`/`6`-exp counting, squarefree/power values) and test implications from `AbcInequalityRationals.lean`, `ExtendedRiemannHypothesis.lean`, or `TorsionConjecture.lean`!

For **EVERY** candidate arrow, give a crisp **PROVED (with full quantifier + constant domination proof)**, **CONSTANTS-BLOCKED (quantifiers match, exact constant comparison fails)**, or **QUANTIFIER-BLOCKED** verdict!

### Part B — Complete Constant-Tower Atlas of ALL 41 Files
Build a complete, zero-omission **41-file constant-architecture atlas** classifying EVERY SINGLE ONE of the 41 files into its exact quantitative tier (e.g., `No quantitative bound` / `Single-exp` / `Tower-2..9` / `Ackermann row 4..21` / `constantZero` / `jump`), checking whether ANY previously unseen file shares `constantZero`, `singleBound`, `vojtaConst`, `jump`, or `ack 6/13/17/19/21`!

### Part C — Testing `ErdosSzemeredi.ThreeSets`'s `PMCD` Escape From `W3-06`'s $A_{r,r^2}$ Obstruction
In `W3-06` + Carbon's audit, untrimmed single-set `HMD` was refuted over $\mathbb{Q}$ by $A_{r, r^2} = \{q^i j\}$, while Carbon noted that **distinct-row pruning** $G \subset A \times A$ achieves $E^+(G) = 2|G|$ (`PMCD`: Pruned-Pair / Graph Energy Decomposition!).
- Formulate **`PMCD`** precisely for bounded-degree number fields ($[F:\mathbb{Q}] \le d$, respecting Bloom–Sawin–Schildkraut–Zhelezov's growing-degree counterexample $N_0(d,n) > \frac12 L^{2d}$!), test whether `PMCD` survives ALL families $A_{r,s}$, geometric progressions, and generalized arithmetic progressions, AND test whether `PMCD` + `EffectiveSubspace` / `EffectiveFaltingsCosets` yields a viable attack on `ErdosSzemeredi.ThreeSets` (`tower 9`) — OR construct an explicit finite-set counterexample over $\mathbb{Q}$ breaking `PMCD` too!

### Part D — Standalone Verification Script & Exact JSON Atlas
**IMPORTANT PACKAGING NOTE:** Do **NOT** wrap your deliverables in a `.zip` file (enterprise Chrome blocks `.zip` downloads!). Deliver clean individual files:
1. `verify_w4_08_full_dag_and_pmcd.py` (with `w4_08_exact_results.json`): automated AST/constant extraction across ALL 41 files of `statements_only.tar`, exact verification of every new certified DAG implication's constant-domination inequality, complete 41-file constant-tier atlas, and exact finite-set tests of `PMCD` on $A_{r,s}$ and counterexample candidates with `assert`s enabled!
