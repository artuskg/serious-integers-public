# W20-BIG6-TURN2-6PRO — Strict Clean-Room Continuation (Same Conversation, 4–6 Hour Deep Execution)

Your Turn-1 run (`44m 37s`, `66,733`-byte report, `2,223`-line `W20_research_record.md`, 41-file transport map, `W20_verify.py`, `W20_evidence.tar.gz`) has been archived and secured. This is **Turn 2** in the same **strictly clean-room** conversation: you remain completely isolated from all external campaign results and work exclusively from your attached `statements_only.tar` (`41` unmodified Lean 4 files, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`), your own Turn-1 workspace, and standard published mathematics / Lean 4.34.1 Mathlib definitions.

---

## Critical Lean 4.34.1 / Mathlib Syntax Correction to Your Turn-1 E1 / E2 Verdict

Before continuing, **retract and re-evaluate your Turn-1 E1 and E2 refutations (`SharpMordellConjecture.Statement` and `HeightConjecture.Statement`)**, because they rested on a **Lean 4 / Mathlib parser precedence error**:

In pinned **Lean 4.34.1 / Mathlib**:
- Addition `+` has precedence **`65`** (`infixl:65 " + "`).
- Finite sum **`∑`** (`Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean:181`) has body precedence **`67`**:
  ```lean
  syntax (name := bigsum) "∑ " bigOpBinders BigOpWith ? ", " term:67 : term
  ```
- Finitely-supported sum **`∑ᶠ`** (`Mathlib/Algebra/BigOperators/Finprod.lean:119`) likewise has body precedence **`67`**:
  ```lean
  notation3 "∑ᶠ " (...) ", " r:67:(scoped f => finsum f) => r
  ```

Because **`65 < 67`**, the Pratt parser terminates BOTH `∑` and `∑ᶠ` **before** `+`! Therefore:
1. `SharpMordellConjecture.lean:620`:
   ```lean
   (∑ᶠ l ∈ P.bad, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F
   ```
   literally parses as:
   $$\frac{\left(\sum_{l \in P.\mathrm{bad}} \log N(l)\right) + \log |D_F|}{[F : \mathbb Q]},$$
   with $\log |D_F|$ **OUTSIDE** the sum! When `P.bad = ∅`, `P.conductor` is **$\frac{\log |D_F|}{[F : \mathbb Q]}$**, **NOT `0`**!
2. `HeightConjecture.lean:222`:
   ```lean
   ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K)
   ```
   literally parses as:
   $$\frac{\left(\sum_{w \in S} \log N(w)\right) + \log |D_K|}{[K : \mathbb Q]},$$
   again with $\log |D_K|$ **OUTSIDE** the sum! When `S = ∅`, the discriminant term **remains present**!

*(Check `SharpMordellConjecture.lean:310,373` and `ShafarevichVarieties.lean:47` as well — all use the same Mathlib `term:67` convention!)*

**Immediate Turn-2 Audit Step (First 10% of Turn 2):**
1. **Re-analyze your two Turn-1 families (`f_N(X) = X^3 - N X^2 + (N-1)X + 1` and everywhere-good `E_J` over `[K:\mathbb Q] \le 144`) under the TRUE parsed definitions:**
   - Compute the exact asymptotic ratio of $H(F_N, P_N)$ vs $\frac{1}{3}\log|D_{F_N}|$ on your cubic exceptional-unit family (does it still test sharpness or fall strictly below slope `1`?), and compute the exact ratio of $h_J$ vs $\frac{1}{[K:\mathbb Q]}\log|D_K|$ on your glued everywhere-good family `E_J` (checking whether $[K:\mathbb Q] \le 144$ and $\log|D_K|$ stay consistent with `HeightConjecture`'s literal slope `1/2 + 1/(n+1)` — note that if $\frac{h_J}{\log|D_K|/[K:\mathbb Q]}$ ever exceeded $1/2$, THAT would be a genuine mathematical test, whereas if $\log|D_K|/[K:\mathbb Q] \ge 2 h_J$, it confirms consistency!).
2. **Audit your own Turn-1 `L1` (`ArtinHolomorphy.Statement => DedekindConjecture.Statement`, including compositum) line-by-line** against the literal Lean definitions in `statements_only/ArtinHolomorphy.lean` and `statements_only/DedekindConjecture.lean` (verifying non-Galois extensions $K/k$, compositum $K_1 K_2 / K_1$, every ramified/bad Euler factor, inertia invariants, and exact `zeta` vs `ArtinL` normalization).
3. **Check whether ANY genuine (non-precedence) specification fault exists** anywhere across all 41 files — if none exists, state cleanly that all 41 unmodified statements remain open targets with zero refuted characteristic-zero receivers!

---

## Core Turn-2 Mission (90% of a Full 4–6 Hour Clean-Room Deep Discovery Pass!)

Your Turn-1 run ended early at `44m 37s` and honestly concluded that neither Locked Construction #1 (`B`) nor Locked Construction #2 (`C`) passed your originality gate or yielded a new foundational theory of $\mathbb Z$. **Now use the full 4–6 hour window (deploying your full specialist + hostile-referee discipline) to hunt genuinely NEW characteristic-zero mathematics!**

Do **not** retreat into survey tables, archive re-inventories, or re-proving classical textbook facts. Commit deeply to **at least two genuinely ambitious, original characteristic-zero research attacks** emerging directly from your own Turn-1 41-file Frobenius/char-$p$ separation map:

### Attack Pillar 1 — Invent a Genuinely New Characteristic-Zero Carrier Separating $\mathbb Z$ from Your Own Turn-1 `F`-Counterexamples (`AbcInequalityFields`, `SharpMordellConjecture`, `HeightConjecture`, `VojtaConjecture`, `SzpiroConjecture`)
In Turn 1 you proved exact positive-characteristic counterexamples across the Diophantine/geometric files (`x = t^{p^e}`, isotrivial-twist point families, fixed-support Frobenius moduli families) and showed in `B3` that over $\mathbb F_p(t)$ the failure is precisely controlled by the Frobenius inseparability degree $q_p(x)$.
- **The foundational question:** Over $\mathbb Z$ (and number fields $F$), there is NO Frobenius endomorphism $x \mapsto x^p$ and NO global derivation $d/dt$ — yet the exact same inequalities (`AbcInequalityFields`, `SharpMordell`, `HeightConjecture`, `Vojta`) are conjectured to hold!
- **Your Turn-2 discovery goal:** Construct, test, and try to prove (or sharply obstruct!) a **genuinely new global characteristic-zero invariant / arithmetic differential / lattice / height carrier** directly targeting one concrete universal Diophantine inequality in the archive — for example:
  - A genuinely new characteristic-zero replacement for the Wronskian $W = A'B - AB'$ on number-field triples / elliptic models / $3$-punctured $\mathbb P^1$ that **explicitly fails** on your Turn-1 $\mathbb F_p(t)$ Frobenius family $x = t^{p^e}$ AND survives unbounded-degree / varying-field tests (including your own cubic unit family $f_N$ and everywhere-good elliptic family $E_J$!);
  - **AND/OR** an exact quantitative bridge linking `HeightConjecture` / `BogomolovMiyaokaYau` / `VojtaConjecture` / `EffectiveSubspace` / `AbcInequalityFields` directly from the literal Lean predicates in `statements_only.tar`, isolating the **single smallest missing arithmetic inequality** separating characteristic $0$ from $\mathbb F_p(t)$!

### Attack Pillar 2 — Deep Original Attack on ONE Non-Diophantine Pillar From Your Own Turn-1 Map (`ArtinHolomorphy` / `ExtendedRiemannHypothesis`, OR `ErdosSzemeredi` / `SkolemProblem` / `SkolemPositivity`)
Pick the strongest, most fertile non-Diophantine target from your own Turn-1 forensics and push it to genuine new theorems + exact computations:
- **Option 2A (`ArtinHolomorphy.lean` & `ExtendedRiemannHypothesis.lean`):** In Turn 1 you noted `ArtinHolomorphy.lean` uses genuine representations, inertia invariants, Frobenius determinants, and convergent Euler products (and proved `L1`: `Artin => Dedekind`), while over $\mathbb F_p(t)$ constant-field characters fail and Weil's theorem holds for geometric numerators. Attack the exact gap over $\mathbb Q$ / number fields: construct explicit non-monomial test cases (e.g., $A_5$ / $2.A_5$ representations, both odd and totally real even cases!), prove sharp new structural obstructions separating genuine Artin representations from virtual Brauer pretenders, and attack exact analytic criteria (explicit formulas, functional-equation kernels, period/trace invariants) for holomorphy / zero location!
- **Option 2B (`ErdosSzemeredi.lean` `ThreeSets` & `SkolemProblem.lean` / `SkolemPositivity.lean`):** In Turn 1 you proved `ThreeSets` fails **uniformly** in characteristic $p$ (`U`), while **fixed-$p$ `ThreeSets` remained unresolved**, AND you built the exact translation coaction `C1/C2` (`u_n(z) = (z+3)^n - z^n - 3`) with a decidable nonperiodic char-$p$ countermodel! Push BOTH: resolve fixed-$p$ `ThreeSets` rigorously, extend `C1/C2` to higher-order linear recurrences / quantitative Skolem-positivity obstructions over $\mathbb Z$ vs $\mathbb F_p[t]$, and determine whether the absence of finite subrings / real ordering yields a genuine new theorem toward `ErdosSzemeredi.lean` or `SkolemPositivity.lean`!

*(You may push BOTH 2A and 2B if your specialist slots support it, or go ultra-deep on Pillar 1 + your chosen Pillar 2!)*

---

## Mandatory Strict Clean-Room, Verification, and Packaging Rules
1. **Strict Clean-Room Discipline:** Work exclusively from `statements_only.tar`, your Turn-1 workspace, and standard published mathematics. All 41 input `.lean` files remain byte-identical.
2. **Honesty & Originality Gate:** Every claimed theorem must pass a hostile independent referee check inside your run (checking exact Lean 4.34.1 parser precedence, every quantifier, every edge case, and literature originality). Keep **Gate C** strictly honest (`0/6` unless an actual universal archive statement is proved unconditionally).
3. **Executable Verification & Fresh Turn-2 Artifacts (attach downloadable files at the end!):**
   - `W20_BIG6_TURN2_research_record.md`
   - `W20_BIG6_TURN2_verify.py` (with `--selftest` and adversarial negative controls!)
   - `W20_BIG6_TURN2_results.json`
   - `W20_BIG6_TURN2_evidence.tar.gz` (with exact byte count, member count, and SHA-256 printed inline!)
   - `W20_BIG6_TURN2_SHA256SUMS.txt`
4. **Inline response markers (mandatory):** Wrap your full final Markdown response in:
   - Opening line: `=== W20-BIG6-TURN2-6PRO BEGIN ===`
   - Closing line: `=== W20-BIG6-TURN2-6PRO END ===`
   Include **PART I** (Executive Verdict, `=== CONTINUATION_STATE ===`, E1/E2 Retraction & Discriminant Analysis, Complete Proofs & Certificates, Strict **List B** vs **List A**, Gate C) and **PART II** (H/S/M/R/P Dossier continuation, Top Ranked Leads, Reproduction & Archive SHA-256).
5. **If an internal 4-hour wind-down triggers:** Prioritize securing all completed proofs, exact certificates, standalone verifier, and downloadable `.tar.gz` / `.md` artifacts FIRST, emitting complete `BEGIN` ... `END` markers and `=== CONTINUATION_STATE ===`!
