# Stage-B Wave 2 — Sol `xhigh` Campaign 08: Complete 41-File Dependency DAG, Exact Constant-Propagation Ledger & Unified Lean 4 Interface Spine

**Premise (fixed):** Assume Levent Alpöge & colleague's attached 41 Lean 4 statement files (`statements_only.tar`) are mathematically sound. Pure-Mathematical Filter Rule applies.

---

## 1. Mission Motivation

Across Wave 1, we uncovered several striking quantitative links across the 41 Lean files in `statements_only.tar`:
- `ConstantZero.lean`: 6-fold tower in $1000 k^8$ (split $3+1+2$); diagonal `comparisonConstant` is single-exp in $k^8\log k$.
- `AbcInequality.lean` & `AbcInequalityRelative.lean`: fixed-degree sharp `abc` is literally the $k = \mathbb{Q}$ case of `AbcInequalityRelative` (digit-for-digit); `(d+3)!` is spent on accuracy; `log(2d)` is auxiliary variable count.
- `LogarithmicHeights.lean` (`ack 19`) $\implies$ `MarkedLogSpecial` (`ack 21 (g+6)`) $\implies$ `Hyperbolic.lean` / `LogarithmicHyperbolic.lean`.
- `FourTermEquation.lean`: `ack 13`, `N >= 7`, `N != 8` (sharp by Fable's $N=8$ genus-1 octic $j=432/7$).
- `TorsionConjecture.lean`: `ack 6 (g+9)` (one row above `tower`).
- `ErdosSzemeredi.lean`: `tower 9`.
- `ArtinHolomorphy.lean`: zero explicit constants (qualitative holomorphy for ALL nontrivial irreducible $\rho$ over ALL number fields $K$).
- **Crucial open question:** Can `EffectiveRoth`, `EffectiveRidout`, `EffectiveSubspace`, `EffectiveFaltingsCosets`, `FueterPolyaConjecture`, `AbcInequality`, `FourTermEquation`, `TorsionConjecture`, `ErdosSzemeredi`, and `Hyperbolic` ALL be placed into a **single exact, quantitatively checked dependency DAG** directly from the 41 Lean files' actual Ackermann / tower / exponential constants?!

---

## 2. Your 4-Part Mission

### Part A — Complete 41-File Quantitative & Logical Forensic Table
1. Read EVERY SINGLE ONE of the 41 `.lean` files in `statements_only.tar`!
2. Build a complete, machine-extracted table of ALL 41 files listing:
   - File name, namespaces, every public `theorem`/`lemma`/`def` name;
   - Exact constant regime (`none / qualitative`, `elementary / single-exp`, `tower r`, `ack m n`, `constantZero`, `comparisonConstant`, explicit numeric exponents like `2^55`, `2^60`, `80`, `160`, `(d+3)!`, `log(2d)`);
   - Exact mathematical objects quantified over (number field $K$, degree $d$, variety $X$, divisor $D$, representation $\rho$, abelian variety $A$, etc.).

### Part B — Exact Dependency DAG & Ackermann-Row Jump Audit
1. Reconstruct the **minimal mathematically valid dependency DAG** among all 41 files, checking EVERY edge $A \implies B$ quantitatively:
   - Does the classical/known effective reduction $A \implies B$ (e.g., Bombieri–Elkies `AbcRelative` $\implies$ `EffectiveRoth`; `Vojta`/`LogarithmicHeights` $\implies$ `EffectiveSubspace` $\implies$ `EffectiveRidout` / `EffectiveFaltingsCosets` / `FueterPolya`; `LogarithmicHeights` $\implies$ `BombieriLangHeights` $\implies$ `Hyperbolic` / `LogarithmicHyperbolic`; `LevelSeven` + `PlaneOctic` $\implies$ `FourTermEquation`; `ConstantZero` $\implies$ `Abc` / `Vojta` / `ErdosSzemeredi` / `TorsionConjecture` / `ArtinHolomorphy`?) **ACTUALLY fit inside the declared Ackermann row / tower height of $B$**?!
   - **Flag every edge where the constant regime FORCES a direct proof from a root theorem rather than an indirect reduction!** (For instance: if `EffectiveRoth` has a *smaller* or *incompatible* constant than `AbcInequalityRelative`, or if `TorsionConjecture` at `ack 6` sits *below* `BombieriLangHeights` at `ack 21`, or if `ErdosSzemeredi` at `tower 9` sits *below* `EffectiveSubspace`!)
2. **Isolate the EXACT minimal set of independent "Root Theorems" in the 41-file archive:**
   - How many genuinely independent root theorems (not derivable from each other within the declared constant budgets!) exist across all 41 files? Is it 1 (`ConstantZero` / `Vojta` core), 2 (Diophantine height core + `ArtinHolomorphy` / analytic L-function core), or 3? Prove your count directly from the constant/scope audit!

### Part C — Exact Analysis of the Unexplained Numeric Constants (`2^55`, `2^60`, `80`, `160`, `1000 k^8`, `3+1+2` tower)
1. Audit EVERY recurring "magic number" across the 41 Lean files (`1000 k^8`, `2^55`, `2^60`, `80`, `160`, `8192`, `ack 6`, `ack 13`, `ack 19`, `ack 21`, `tower 9`, `(d+3)!`, `log(2d)`).
2. Give the sharpest quantitative derivation/accounting for how each magic constant arises in a standard Roth / Vojta / Bost / Siegel-lemma / Stepanov proof pipeline (separating **proved algebraic identities** like `(r+3)!^160 (n+2)^2 / 8192` from **informed forensic hypotheses**!).

### Part D — Machine-Verified Script & Unified Lean 4 Interface Spine
1. Deliver `verify_w2_08_41file_dag.py` that parses all 41 `.lean` files from the attached `statements_only.tar`, extracts every theorem name and constant formula automatically, checks every Ackermann/tower inequality in your proposed DAG numerically/symbolically, and prints a verified adjacency matrix & minimal root-theorem set.
2. Deliver a clean, self-contained Lean 4 architecture file (`UnifiedDependencySpine.lean`) formalizing the exact root-theorem interface(s) and the verified implication chain across the archive.
