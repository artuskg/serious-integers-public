# Stage-B Wave 10 Campaign W10-03 (`6 Pro`, Pure Math + Exact Python): Core Engine / "The Right Definition" — Breaking the `m ≤ 2√x` Barrier, Resolving Carrying Volume, & Unifying the 41-Statement Mechanism

## 0. Custody, Mode & Strict Pure-Mathematical Filter
- Attached archive: `statements_only.tar` (41 unmodified Lean `4.34.1` files; expected SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). Verify the TAR SHA-256 first and inspect the exact definitions in `SharpMordellConjecture.lean`, `BombieriLangHeights.lean`, `BogomolovMiyaokaYau.lean`, `ArtinHolomorphy.lean`, `ExtendedRiemannHypothesis.lean`, `AbcInequalityRelative.lean`, and `EffectiveSubspace.lean`.
- **DO NOT spend time writing uncompiled Lean code in this run!** Deliver **deep pure mathematics + exact Python/SymPy computational tests** (exact rational/integer/number-field/p-adic calculations). No `.lean` fence is required or expected.
- **No external network / tool bans:** NEVER run `lake`, `elan`, or `curl`; NEVER invoke external repo connectors; NEVER deliver `.zip` bundles.
- **Pure-Mathematical Filter Rule:** Only genuine mathematical constructions, rigorous proofs, exact counterexamples, and quantitative obstructions count. Never argue from human engineering timelines or library availability.

---

## 1. Exact State of Our Reverse-Engineering After Waves 1–9 (The 4 Sharp Obstructions)

We have audited all 41 December 8 statements, the November `grh-lean` (`72fead10`) precedent (`grh/` and `grh-compact/`), and every candidate construction across Waves 1–9. Four **proved, concrete obstructions** now pin down what "the right definition" MUST overcome:

1. **Obstruction 1 — November's `m ≤ 2√x` Quadratic-vs-Linear Lift-Cost Barrier (`72fead10` + `W8-03r`):**
   - In November's `grh-lean`, `New.Data` explicitly carries the hard field `m ∈ [√x, 2√x]` (filled by a `2^a · 3^b` smooth integer).
   - Why? Because November lifts a **single** CM-theta/elliptic-modular object of weight/degree `m`: the archimedean/analytic lift cost grows **quadratically** as `O(m²)`, while the multi-prime `Stepanov`/vanishing gain across primes `p ≤ x` grows **linearly** in `m` (`~ m · x / log x`) — forcing `m ≲ √x` (so `m² ≲ x`!).
   - That barrier is precisely what keeps November's CM-theta mechanism confined to **Dirichlet `L`-functions / abelian twists** where a single auxiliary parameter suffices, and kills naive generalizations to `GL_2` or Diophantine heights!

2. **Obstruction 2 — Intrinsic Carrying-Volume Loss in `CompactIndexLe` (`W8-01` & `W9-01`):**
   - In November's `grh-compact/`, `IndexLe` allows a **twist-dependent carrying matrix** `M_χ` at each place subject to a **twist-independent** loss bound `δ`, and feeds into `one_determinant`.
   - `W9-01` proved a strict separation: twist-dependent carrying can beat common carrying ($\delta_{\mathrm{dep}} = \log p < 2\log p = \delta_{\mathrm{indep}}$) while surviving `one_determinant`.
   - **HOWEVER**, `W8-01` and `W9-01` ALSO proved an **intrinsic comparison obstruction**: on a concrete lattice with a twist family, if you charge the actual arithmetic index / covolume of the carried family (rather than inserting an unproved external product-formula lower bound), the naive determinant loses its negative-volume advantage (e.g., on the moving quadratic family $x_u = u + 7^m \sqrt{2}$ or on an inert CM curve $E: y^2 = x^3 - 2x$, where the one-point flag determinant of all successive jets is $\prod i!$ regardless of formal group, and a split CM lift loses its congruence on the contracted disc!).

3. **Obstruction 3 — Ordinary-Prime Height-1 Jet Blindness on `11a1` & Crystalline `4m`-Pole Wall on `A₅` (`W8-02r` & `W8-03r`):**
   - On the elliptic curve `11a1` (`y² + y = x³ - x² - 10x - 20`), `W8-03r` proved that the sharp uniform lower bound on height-1 ordinary-prime jets is **literally `0`** — November's height-1 mechanism is completely blind to the Frobenius trace $a_p(11a1)$ at ordinary primes!
   - On the totally real icosahedral (`A₅`, discriminant `41959²`) Artin target, `W8-02r` proved that exact Cartier–Manin data separate the first genus-29 counterfeit, **but** any fixed-precision polynomial Frobenius realization retains **$4m$ spurious poles** (preventing a direct Landau sign argument on $\Re s = 1/2$ without an exact nonabelian `5A` vs `5B` signed input!).

4. **Obstruction 4 — Four Shared Structural Fingerprints Across the 41 Statements:**
   Read these four files directly from `statements_only.tar` and confront them side-by-side:
   - **`SharpMordellConjecture.lean` (`Arithmetic.MilnorWood`):** `FormsLe` (raw sum bound), `HasUnitMass` (`≤ 1` mass normalization), genus-2 pluriform spaces (`h⁰ = 2, 3, 5, 7`), and the twelve-leaf `SharpMordell` core reaching `nestedBound 24` ($J^{24}$).
   - **`BombieriLangHeights.lean`:** `IsDisc` (pole-order window `[2g, 4g]` with radius scaling `μ ^ ord f`), `MarkedHeightAt`, and `logJacobian` over an auxiliary function field.
   - **`BogomolovMiyaokaYau.lean`:** The exact $C^1$ concave profile `rho`, node thickness `tau`, and signed Arakelov invariant `κ` (where `BoundsWith ↔ finite_support ∧ I3 ∧ I4` for $g \ge 2, \varepsilon \ge 0$).
   - **`AbcInequalityRelative.lean` & `EffectiveSubspace.lean`:** `comparisonConstant(b, n, k)` (before restriction to `(k², k, k)`), `derivativeConstant`, relative degree `r`, the factor `((r + 3)!) ^ 160`, and the single-different preservation (`log |discr F|` appearing with slope 1 rather than quadratic Wronskian loss `n(n-1)/2`).

---

## 2. Four Concrete Mathematical Tasks (Construct, Test Numerically, or Prove a Sharp Obstruction!)

We do **NOT** want philosophical essays or vague "maybe it's prismatic cohomology" hand-waving. Attack these four concrete mathematical questions with **explicit constructions, exact formulas, and Python computations**:

### Task 1: Breaking the `m ≤ 2√x` Quadratic Lift-Cost Barrier on a Concrete Arithmetic Benchmark
- **Diagnose sharply:** Exactly WHY does November's single-object lift pay $O(m^2)$ while gaining $O(m \cdot x/\log x)$?
- **Construct & test a candidate replacement** where the archimedean/analytic complexity grows **sub-quadratically** (or where the simultaneous prime-vanishing gain grows **super-linearly** in the complexity budget) on ONE concrete benchmark:
  - Either a concrete **multi-prime `Stepanov` / Frobenius-correspondence / adelic-disc** system for $a_p(11a1)$ across primes $p \le X$ (test numerically for $X = 50, 100, 200$!), OR
  - A concrete **moving-height Diophantine determinant** on $x_u = u + 7^m \sqrt{2}$ (`u ∈ {0, 1, 2}`, `m = 1..8`) or $E: y^2 = x^3 - 2x$ (first 12 rational multiples $nQ$) where you explicitly compute BOTH the archimedean norm upper bound AND the exact finite-place divisibility / index lower bound!
- **Pass/Fail discipline:** Explicitly compute the ratio `(total finite-place gain) / (total archimedean + carrying-index cost)` as a function of $m$ or $X$! If your first candidate STILL loses to `m ≤ 2√x` or to the `∑ (p - 1)` width cost, **report the exact failure numerically**, diagnose WHY, and test a genuinely different mathematical mechanism (e.g., graded/filtered norm, adelic capacity, Arakelov `rho`/`tau` metric, or non-polynomial/Witt/Habiro differential operator)!

### Task 2: Resolving the `CompactIndexLe` Intrinsic Carrying-Volume Obstruction (`W8-01`/`W9-01`)
- Take the exact `W9-01` setup (twist-dependent carrying `M_χ` with loss `δ_dep < δ_indep` feeding `one_determinant`) AND the exact `W8-01` negative-volume obstruction.
- Ask and decide mathematically: **What extra structure on the lattice/section space (NOT an assumed external product-formula lower bound!) forces an intrinsic lower bound on the determinant covolume that beats the carrying loss `δ_dep`?**
- Specifically test two concrete candidates side-by-side:
  - **Reading K′ (intrinsic lattice / twisted Arakelov height):** Can a genuine arithmetic lattice (e.g., global sections of a metrized line bundle on an arithmetic surface, or `FormsLe`/`HasUnitMass` on a genus-2 curve like `277.a.277.1` from `W9-03`!) realize `CompactIndexLe` with a provably positive net margin after paying the ACTUAL carrying index? Compute it explicitly on a small finite-dimensional example!
  - **Reading D (tangent/jet object over an absolute base, `IsDisc`):** On a genus-1 or genus-2 pointed curve (remember `IsDisc` is vacuous at genus 0 because `[2g, 4g] = {0}`, so genus `g ≥ 1` is the FIRST nontrivial case!), construct an explicit pointed Laurent algebra satisfying `IsDisc` at pole orders `[2g, 4g]` (`[2, 4]` for `g = 1`, `[4, 8]` for `g = 2`), compute its exact `FormsLe` / `HasUnitMass` / `logJacobian` quantities, and test whether `IsDisc` avoids the $\prod i!$ one-point flag-determinant collapse!

### Task 3: Overcoming `11a1` Ordinary-Prime Height-1 Blindness & the `A₅` `4m`-Pole Obstruction
- On `11a1` (`y² + y = x³ - x² - 10x - 20`), `W8-03r` showed height-1 jets see $0$ at ordinary primes.
  - Compute explicitly at primes $p \in \{5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ (where `11a1` is ordinary except supersingular `p = 19, 29`, wait: check exact $a_p(11a1)$ mod $p$!) what **minimum height / jet order / Frobenius-lift invariant** (e.g. Serre–Tate canonical lift, $p$-adic $\sigma$-function, Monsky–Washnitzer Frobenius matrix $F_p$ with trace $a_p$, or $p$-adic Cartier operator / Hasse–Witt + next jet!) FIRST detects the EXACT sign and magnitude of $a_p(11a1)$ — and compute its **EXACT denominator / degree / archimedean height cost** as a function of $p$!
  - Does that cost grow like $O(p)$, $O(p^2)$, $O(\log p)$, or $O(1)$? Contrast explicitly with what ERH for `L(11a1, s)` requires ($\sum_{p \le X} a_p \log p$ vs $\sqrt{X}$)!
- On the totally real `A₅` (`41959²`) Artin target:
  - What concrete local invariant (beyond fixed-precision polynomial Cartier–Manin, which hits `W8-02r`'s $4m$-pole wall) cleanly separates `5A` vs `5B` with the right sign on $\Re s = 1/2$? Test whether a **nonabelian Frobenius correspondence / Brauer-induction signed determinant / Artin-Schreier-Witt or Galois-equivariant `IsDisc` pairing** avoids the $4m$-pole obstruction!

### Task 4: Unification Verdict — One Common "Right Definition" vs Two/Three Distinct Engines?
- Synthesize your exact computations from Tasks 1–3 against the exact Lean statements in `SharpMordellConjecture.lean`, `BombieriLangHeights.lean`, `BogomolovMiyaokaYau.lean`, `AbcInequalityRelative.lean`, `EffectiveSubspace.lean`, and `ArtinHolomorphy.lean`:
  1. Write down the **sharpest concrete mathematical candidate** for "the right definition" (complete with exact algebraic/metric data, exact inequality it must satisfy, and exact way it specializes to: (a) `IsDisc` / `MarkedHeightAt`, (b) `FormsLe` / `HasUnitMass` / `BMY` `rho`/`tau`/`κ`, (c) `AbcRelative` single-different preservation, and (d) `ERH` / `Artin` Stepanov step).
  2. State **EXACTLY which of Obstructions 1–4 your candidate already clears (with verified numerical proof) and which specific quantitative wall remains open**.
  3. Give **3 concrete, falsifiable, next-wave computational/formal tests** (exact curves, fields, primes, and numerical pass/fail thresholds) that cleanly separate your top candidate from competing architectures!

---

## 3. Deliverable Format
- Verify TAR SHA-256 first and confirm all 41 archive files remain unchanged.
- Present complete mathematical derivations, explicit Python-verified tables/certificates (reporting exact scripts/checks run), and clear `PROVED` / `COMPUTED` / `REFUTED` / `OPEN` verdicts for every sub-claim. No uncompiled Lean file needed.
