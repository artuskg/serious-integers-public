# BIG8-6PRO — Independent Foundational Discovery Across All 41 Unmodified Archive Statements (4–6 Hour Subagent Architecture)

**Attached input:** `statements_only.tar` (`346,624` bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`), containing 41 unmodified Lean 4 files. Do **not** modify any of the 41 files. Cite exact `statements_only/<File>.lean:lo–hi` line bindings for every claim.

**Lean 4.34.1 / Mathlib Operator-Precedence Reference (Standard Grammar Specification):**
In pinned Lean 4.34.1 / Mathlib, the schematic operator precedences are: `≤`, `=` at `50`; `+`, `-` at `65`; big-operator bodies of `∑` (`Finset.sum`) and `∑ᶠ` (`finsum`) at `67`; `*`, `/` at `70`; scalar multiplication `•` at `73`. Thus `∑ x ∈ s, f x + g` parses as `(∑ x ∈ s, f x) + g`, and `∑ᶠ x ∈ s, f x + g` parses as `(∑ᶠ x ∈ s, f x) + g`, whereas `*`, `/`, and `•` stay inside the sum body.

---

## Complete Archive Inventory (All 41 Files)

All 41 files in `statements_only.tar` end in `statement := sorry` and share no imports:
- **Diophantine geometry, heights, approximation, and curves (31 files):** `AbcInequalityFields`, `AbcInequalityRationals`, `AbcInequalityRelative`, `BogomolovMiyaokaYau`, `BombieriLangConjecture`, `BombieriLangHeights`, `BombieriLangHypersurface`, `EffectiveFaltings`, `EffectiveFaltingsCosets`, `EffectiveMordell`, `EffectiveMordellSharp`, `EffectiveRidout`, `EffectiveRoth`, `EffectiveShafarevich`, `EffectiveSubspace`, `FourTermEquation`, `HeightConjecture`, `LangSilvermanConjecture`, `MordellPlaneCurves`, `SerreUniformityQuestion`, `ShafarevichVarieties`, `SharpMordellConjecture`, `SzpiroConjecture`, `SzpiroConjectureSharp`, `TorsionConjecture`, `UniformBombieriLang`, `UniformMordellCount`, `UniformMordellCountSharp`, `VojtaConjecture`, `ZilberPinkConjecture`, `ZilberPinkHeights`.
- **Analytic number theory & class groups (4 files):** `ArtinHolomorphy`, `ClassGroupsAndFields`, `DedekindConjecture`, `ExtendedRiemannHypothesis`.
- **Additive, polynomial, and linear-recurrence rigidity (6 files):** `ErdosSzemeredi`, `FueterPolyaConjecture`, `FueterPolyaExplicit`, `PolynomialValues`, `SkolemProblem`, `SkolemPositivity`.

---

## Core Mission — Discover the Single Foundational Theory of $\mathbb Z$ Behind All 41 Unmodified Statements

Work exclusively from `statements_only.tar`, standard published mathematics, and your own independent calculations and proofs. Your goal is to discover, formulate, prove theorems inside, and adversarially stress-test a **genuinely original foundational mathematical theory of $\mathbb Z$** explaining why all 41 statements are simultaneously conjectured to hold — identifying precisely which properties of $\mathbb Z$ each family actually depends on!

---

## Mandatory 4–6 Hour Execution Plan (5 Overlapping Specialist Roles + Hostile Referee)

Allocate your full 4–6 hour budget cleanly: ~10% exact archive forensics & independent implication-basis derivation, ~15% rival foundational theories & separating-theorem design, **~65% deep original proof construction + exact computation**, ~10% hostile internal audit & packaging. Do **not** settle for surveys, textbook summaries, or trivial special cases!

### Pillar 1 — Independent Minimal Implication Basis of All 41 Literal Predicates
1. Inspect ALL 41 files directly from `statements_only.tar` and derive independently a **minimal generating basis (implication DAG)** over all 41 literal statements — explicitly reporting TWO separate counts with line-by-line justifications:
   - **Exact printed constants / tower / Ackermann / computability clauses**, and
   - **Qualitative / flexible constants** (explicitly marking every gap where printed constants, field normalizations, or quantifier orders block an arrow!).
2. **Literal Constant/Tower Challenge on Boundary Leaves:** Pick at least TWO isolated combinatorial / recurrence / polynomial-value / explicit-pairing leaves (`ErdosSzemeredi`, `SkolemProblem`, `SkolemPositivity`, `PolynomialValues`, `FueterPolyaExplicit`, `FourTermEquation`) and either **prove a new literal-Lean implication** linking them to other archive files at the exact printed constant/computability budget, **or** prove an **unconditional quantitative obstruction** showing why the printed constant or quantifier shape blocks naive reductions.

### Pillar 2 — Two Independently Constructed Rival Foundational Theories + One Separating Theorem
Rather than committing prematurely to one narrative, **deploy two independent specialist subgroups (locked separately before comparison!)** to construct **TWO genuinely distinct candidate foundational theories of $\mathbb Z$** (e.g., contrasting different algebraic, metric, cohomological, dynamical, model-theoretic, or analytic structures):
1. **Ring Truth Table (Mandatory for EVERY Proposed Axiom):** Evaluate each proposed foundational axiom across ALL SIX test rings/fields:
   $$\mathbb Z, \qquad \mathcal O_K, \qquad \mathbb F_p[t]\;\text{(fixed }p\text{)}, \qquad \mathbb F_p[t]\;\text{(uniform as }p \to \infty\text{)}, \qquad \mathbb Q[t], \qquad \mathbb Z_p,$$
   supplying **one explicit proof or counterexample per cell**! (Note carefully where function-field analogues such as separable `abc` or Weil RH *are* theorems rather than failures!)
2. **Hard Intra-$\mathbb F_p(t)$ Non-Triviality Gate:** Merely detecting $\operatorname{char} = 0$ (e.g., bolting $p \ne 0$ or $|1+\dots+1|_\infty = n$ onto existing predicates) **FAILS**. For any archive statement whose positive-characteristic analogue fails only on an exceptional locus inside $\mathbb F_p(t)$ while holding off that locus, your foundational invariant MUST **quantitatively isolate that failure locus inside $\mathbb F_p(t)$** AND yield a non-trivial proved inequality or cross-cluster implication over $\mathbb Z$!
3. **One Separating Theorem:** Derive an explicit **separating theorem** where your two rival foundational theories yield **identical predictions on baseline phenomena** yet **opposite predictions on a newly derived infinite arithmetic family**, and adjudicate between them by exact proof or certified computation!

### Pillar 3 — Deep Original Constructive Attack on at Least Two Major Archive Pillars
Derive and rank competing mechanisms and adversarial worlds independently from the literal predicates (justifying your selection before testing), then commit deep proof + computational firepower (Python / SymPy / PARI / Arb / C) across **at least TWO distinct clusters** (e.g., one Diophantine / geometric / height cluster AND one analytic / class-group OR additive / linear-recurrence cluster):
- Test every new construction on the **smallest genuinely hard arithmetic cases not covered by known theorems** (e.g., non-solvable Galois representations, higher-genus / higher-dimensional height families, or extremal class-group / sum-product / recurrence families — justifying your choices directly from the archive!).
- **Hostile Countermodels:** For every candidate theorem or mechanism, construct **at least two minimal adversarial countermodels of your own design** proving that dropping any single hypothesis of your candidate theory makes the conclusion false!

### Pillar 4 — Synthesis & Three Falsifiable Predictions
Synthesize your surviving proved results, ring truth tables, and separating-theorem verdict into a **concrete, falsifiable proposal** for the unifying theory of $\mathbb Z$:
1. Exact mathematical objects and axioms (zero handwaving),
2. Which of the 41 archive statements follow (and the exact smallest remaining proof obligation for each open statement),
3. At least **3 sharp, computationally testable falsifiable predictions**!

---

## Mandatory Honesty, Verification, and Packaging Rules
1. **Strict 41-File Status Table (Zero Wishful Thinking):** Report an explicit **41-row theorem-status table** covering every unmodified `.lean` file (`PROVED-FULL` / `CONDITIONAL` / `PARTIAL` / `OPEN`), marking a file `PROVED-FULL` ONLY if the **literal unmodified Lean predicate** (all quantifiers, constants, and computability clauses) is proved unconditionally! Separate **List B** (proved / exact-computed in stated scope) from **List A** (open / heuristic).
2. **Executable Verification & Downloadable Package (attach at the end!):**
   - `BIG8_REPORT.md`
   - `BIG8_COMPLETE.zip` (exact byte count, member count, standalone `--selftest` verifier with adversarial mutation controls, and SHA-256 printed inline!)
   - `REPRODUCE.md`
3. **Inline response markers (mandatory):** Wrap your full final Markdown response in:
   - Opening line: `=== W20-BIG8-6PRO BEGIN ===`
   - Closing line: `=== W20-BIG8-6PRO END ===`
   Include **PART I** (Executive Verdict, `=== CONTINUATION_STATE ===`, 41-Row Theorem-Status Table, Complete Proofs & Certificates, Strict **List B** vs **List A**) and **PART II** (Structured Research Dossier: Hypothesis / Stress-Test / Failure Locus & Surviving Lemma / Smallest Residual Obligation / Next Pivot for each specialist, Top Ranked Leads, Reproduction & Archive SHA-256).
4. **If an internal 4-hour wind-down triggers:** Prioritize securing all completed proofs, exact certificates, standalone verifier, and downloadable `.zip` / `.md` artifacts FIRST — never terminate silently without emitting `=== W20-BIG8-6PRO BEGIN ===` ... `=== W20-BIG8-6PRO END ===`!
