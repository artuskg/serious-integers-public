# Wave 9 (`W9-03`) — Deep Mathematical, Forensic & `[lean-direct]` Audit of `BogomolovMiyaokaYau.lean` (Arakelov `detDegree`, Sharp `rho`/`tau` Dominance & Explicit Semistable `GlobalModel` Over $\mathbb{Z}$)

You have the attached December 8, 2026 Lean archive (`statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Background

`BogomolovMiyaokaYau.lean` (`331` lines) is one of the 33 generating source SCCs in the December 8 archive that has **never** received a dedicated deep mathematical and `[lean-direct]` audit. Its `Statement` is a 7-conjunct package in `Arithmetic.Parshin.SchemeSetting`:
1. `ComputableBounds`: `∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ g d n ε, 2 ≤ g → 1 / (n + 1) ≤ ε → BoundsWith g d ε (A (g, d, n))`
2. `SectionIdentities`: local chart generators, `GlobalSections` characterizations, finite rank over $\mathcal{O}_E$, and generic span equal to `C.pluriforms ∅ m`
3. `DegreeIdentities`: existence of `IsFrame`, nonvanishing & quotient-index identity for `wedgeIndex`, positivity/finiteness of `wedgeNorm` and `integral`, scaling relation `detDegree C 1 ξ' s' t' = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)`
4. `NodeIdentities`: non-smoothness $\iff$ unique positive thickness `IsThick`, and finiteness of all nodes across `PrimeSpectrum A`
5. `RankEq`: `finrank (𝓞 E) (GlobalSections C' f i 1) = C.genus` and `finrank (𝓞 E) (GlobalSections C' f i m) = (2 * m - 1) * (C.genus - 1)` for `m ≥ 2`
6. `FibreIdentities`: equivalence of `IsModel` with proper flat pullback whose geometric fibers are formally smooth or nodal (`IsNode ... 0`)
7. `GlobalModel`: `∃ (C : SmoothCurve ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳), 2 ≤ C.genus ∧ IsStable C f i`

Inside `BoundsWith`, the archive defines:
- `κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E` (where `2 : ℝ≥0` scales Lebesgue volume `2 • volume`, matching $|dz \wedge d\bar z| = 2\,dx\,dy$, while `ξ₂` is a frame for $m = 2$ and `ξ₁` for $m = 1$ — i.e., Noether's formula `12 λ - δ = ω²`!),
- `δ = nodeSum f / finrank F E`,
- `rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)`,
- `tau C l := sInf (insert (2 * g - 2) {r | ∃ model over Local l, r = rho g (∑_{q ∈ Node} 1 / q.1.2)})`,
- And **four** inequalities in `BoundsWith`:
  - (I1) `κ ≤ (2g - 2 + ε) Δ + (1 + ε) ∑ (min (2g - 2) (3 * nu)).toNat * N l + A`
  - (I2) `δ ≤ (4g + 2 + ε) (Δ + ∑_{nu ≠ 0} N l) + A`
  - (I3) `κ ≤ (2g - 2 + ε) Δ + ∑_{nu ≠ 0} (tau C l + ε) * N l + A`
  - (I4) `δ ≤ (4g + 2 + ε) Δ + ∑_{nu ≠ 0} ((2g + 1) / (g - 1) * tau C l + ε) * N l + A`

---

## Pure-Mathematical, Forensic & Specification Targets

### Target 1 — Deep Specification & Sharpness Audit of `BogomolovMiyaokaYau.lean`
Inspect **every single definition** in `statements_only/statements_only/BogomolovMiyaokaYau.lean` lines 1–331 for subtle mathematical truth, edge cases, internal redundancies, or potential falsifying obstructions:
1. **Exact analytic properties of `rho(g, s)` and `tau C l` vs. `min(2g - 2, 3 * nu C l)`:**
   - Prove that for all $g \ge 2$ and $s \ge 0$: `rho g` is continuous, $C^1$-smooth, concave, nondecreasing, $0 \le \mathrm{rho}(g, s) \le \min(2g - 2, 3s)$, with exact equality at $s \le (g-1)/3$ and strict deficit $\mathrm{rho}(g, s) < \min(2g - 2, 3s)$ for all $s > (g-1)/3$!
   - Check the exact relationship between **(I3)–(I4)** and **(I1)–(I2)** in `BoundsWith`:
     - Given `NodeIdentities` (every node has thickness $m_q = q.1.2 \ge 1$, so $1/m_q \le 1$, hence $s = \sum 1/m_q \le \mathrm{card}(\mathrm{Node})$) and taking the infimum over local models, prove whether `tau C l ≤ (min (2g - 2) (3 * nu C l)).toNat` ALWAYS holds!
     - Check carefully whether **(I3) $\implies$ (I1)** and **(I4) $\implies$ (I2)** hold **unconditionally** (pay close attention to the `(1 + ε)` vs `(+ ε)` difference in (I1) vs (I3) when `nu C l = 0` or `min(2g - 2, 3 * nu) = 0`, and check `(2g + 1)/(g - 1) * (2g - 2) = 4g + 2` in (I4) vs (I2)!)!
2. **Forensic check of `IsFrame`, `detDegree`, `wedgeNorm`, `IsModel`, `IsStable`, and `GlobalModel`:**
   - Check the exact Noether/Arakelov normalization of `κ = detDegree C' 2 ξ₂ s₂ t₂ / [E:F] - detDegree C' 2 ξ₁ s₁ t₁ / [E:F]`: verify from `DegreeIdentities` line 209 (`detDegree C 1 = detDegree C a + [E:ℚ] * (n m / 2 * log a)`) how scaling `a` changes `κ` (`n₂ = 3g - 3, m₂ = 2` gives `n₂ m₂ / 2 = 3g - 3`; `n₁ = g, m₁ = 1` gives `n₁ m₁ / 2 = g/2`, difference `(5g - 6)/2 * [E:ℚ] log a` — wait: check if `κ` is invariant under change of frame `(ξ, s, t)` as guaranteed by `DegreeIdentities`!).
   - Check **adversarially** for ANY specification defect or edge case in `BogomolovMiyaokaYau.lean` (e.g., check `integral` at $T \in \mathbb{C}$ when `t` has ramification/poles, check `IsThick` with `π ∈ P, π ∉ P^2`, check `GlobalModel` existence over `𝓞 ℚ = ℤ`, check whether `nu C l = 0` vs `tau C l = 0` works cleanly at good primes!).
3. **Explicit Semistable Genus-2 Curve Over $\mathbb{Q}$ (`GlobalModel` Mathematical Witness):**
   Construct an **explicit, concrete, verified genus-2 curve $C/\mathbb{Q}$** (e.g., hyperelliptic $y^2 + h(x) y = f(x)$ with minimal discriminant $\Delta_{\min}$) whose minimal stable model $\mathcal{X} \to \operatorname{Spec}(\mathbb{Z})$ is **already semistable over $\mathbb{Z}$** (every bad fiber over every prime $p \mid \Delta_{\min}$ is reduced with **only ordinary double points / nodes** — e.g., check Liu's genus-2 minimal discriminant tables for small squarefree or prime-discriminant semistable genus-2 curves like $y^2 + (x^3 + x + 1)y = x^2 + x$ or $y^2 + (x^3 + x)y = -x^3 - x$ with $|\Delta| = 169, 249, 277, 353, 389, \dots$!).
   - Compute its exact genus-2 Igusa–Clebsch invariants $(I_2, I_4, I_6, I_{10})$, exact minimal discriminant $\Delta_{\min} = 2^{-12} I_{10}$, exact reduction at EVERY prime dividing $\Delta_{\min}$ (verifying ordinary double points, exact node count $\nu_p$, exact node thickness $m_p$, exact `rho(2, s_p)` and `tau_p`, exact `δ = nodeSum`!), and check all four inequalities (I1)–(I4) quantitatively on this curve!
4. **Cross-File Relationship Audit (`BogomolovMiyaokaYau` vs. `SharpMordellConjecture` / `SzpiroConjectureSharp` / `AbcInequalityFields`):**
   Determine precisely whether ANY direct archive-typed implication holds between `BogomolovMiyaokaYau.Statement` and `SharpMordellConjecture.Statement` / `EffectiveShafarevich.Statement` / `HeightConjecture.Statement` (or identify the exact missing formal bridge, e.g., Kodaira–Parshin covering family!).

---

## Mandatory Lean `4.34.1` Formalization Requirements (Gate-A v3)

Deliver **one complete, self-contained Lean `4.34.1` (`Mathlib v4.34.1`, commit `d13f23b7`) module** named `DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean` in a **single closed** ```` ```lean ```` code block inside your Markdown reply.

**Strict Gate-A v3 Compliance Rules:**
- **Imports:** `import Mathlib` and `import BogomolovMiyaokaYau` (the unmodified archive file from the attached TAR).
- **Zero cheats:** NO `sorry`, NO `admit`, NO custom `axiom`, NO `unsafe`, NO `set_option maxHeartbeats 0` (use at most `set_option maxHeartbeats 1600000`), NO references to `BogomolovMiyaokaYau.statement`.
- **Mandatory `[lean-direct]` theorems to formalize and prove against unmodified `BogomolovMiyaokaYau.lean`:**
  1. **Complete analytic & monotonicity library for `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.rho`:**
     - `rho_nonneg` ($g \ge 2, s \ge 0 \implies 0 \le \mathrm{rho}\ g\ s$),
     - `rho_le_three_mul` ($\mathrm{rho}\ g\ s \le 3 s$),
     - `rho_le_two_mul_sub_two` ($\mathrm{rho}\ g\ s \le 2 g - 2$),
     - `rho_le_min` ($\mathrm{rho}\ g\ s \le \min (2g - 2) (3 s)$),
     - `rho_mono` (monotone on $s \ge 0$), `rho_continuous` (continuous at $s = (g-1)/3$ and on $s \ge 0$),
     - Strict-gap witness at $s = g - 1$ (`rho g (g - 1) = (5/3)(g - 1) < 2g - 2 = min(2g-2, 3(g-1))`)!
  2. **Exact internal `[lean-direct]` bounds on `tau`, `nu`, `detDegree`, and `BoundsWith`:**
     - Prove `tau_nonneg` and `tau_le_two_mul_sub_two` (for `2 ≤ C.genus`) directly on unmodified `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau`!
     - Prove directly from `NodeIdentities` that every node has `1 ≤ q.1.2`, hence `tau C l ≤ (min (2 * C.genus - 2 : ℕ) (3 * nu C l)).toNat` (verify exact edge cases when `nu C l = ⊤` or `nu C l = 0` — prove exact hypotheses cleanly!), AND prove the **exact internal dominance theorem** showing that clauses (I3)–(I4) of `BoundsWith` imply clauses (I1)–(I2) (at matching or explicit `ε`-rescaled parameters — verify the exact arithmetic of `(2g+1)/(g-1) * (2g-2) = 4g + 2` and `(1 + ε)` vs `(+ ε)`!).
     - Prove exact frame-independence of `κ` directly from `DegreeIdentities` (`detDegree` difference is independent of the choice of frames `ξ₁, ξ₂, s₁, s₂, t₁, t₂`!) AND exact `a`-scaling formula for `κ`!
     - Prove the exact Igusa–Clebsch / discriminant / prime-factorization / nodal-reduction algebraic certificates for your explicit semistable genus-2 `GlobalModel` curve over $\mathbb{Z}$ (with positive & negative controls)!
  3. End with `#print axioms` on every public theorem.

## Output Discipline
- Tag claims explicitly (`[proved]`, `[computed]`, `[obstruction]`, `[open]`).
- Do NOT create `.zip`/`.tar` archives, do NOT run `elan`/`lake`/`curl`. If a Lean `4.34.1` binary is present, you may invoke `lean` directly (never `lake`); otherwise state honestly that it is uncompiled and verify every invariant, discriminant, and finite-field fiber computation with exact Python arithmetic before emitting the complete inline ```` ```lean ```` file.
