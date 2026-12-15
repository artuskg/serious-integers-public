# Wave 23 · Row 27 · Blind Breaker Handback on `PencilArithmetic` & `CoverArithmetic` (Contract v1.0)

**Coordinator Archival Wrapper (`private-archive` v1.0 §4):**
- **Frozen blind worker:** `gemini-4-carbon` (zero-shell, read-only 2-file snapshot: `DirectArrow_Tier1_PolynomialValues_Row27_v2.lean` + `PolynomialValues.lean`, zero prior commentary or verdicts).
- **Coordinator witness execution (`python3 -B`, `12:39Z`):** Verified `72 f_1(x,y) + 9 = (6x - 3)^2 + 2(6y - 2x^2)^2 >= 9` and `f_2(x,y) >= 0` across `[-10,10]^2`, `f_2(-1/2, 0) = -31/64 < 0`, and `f_2(2, 3) = 3`.
- **Coordinator `RESEARCH_GOVERNANCE.md` §5.1 check:** None of Triggers `#1–#6` fire (diagnostic blind breaker finding zero refutation; Gate C/D `+0/6, +0/41`).

---

## Five Mandatory Epistemic Buckets (v2)

### 1. `LOAD-BEARING PROVED` (`DIAGNOSTIC | INDEPENDENT-BREAKER`)
- **Satisfiability / Loophole Check on `Row27.PencilArithmetic` & `Row27.CoverArithmetic` `[implication | independent_audit | class]` (`exec: false`):** Blind 2nd-family inspection of all 2,226 lines of `DirectArrow_Tier1_PolynomialValues_Row27_v2.lean` found **zero `Row19.Supply`-style counterexamples** across 5 countermodel axes (composite/univariate degeneracies, inhomogeneous rational quadratics, `Z^2`-nonnegative / `R^2`-negative sextics, Hermitian `C*`-pencils, and non-convex cones / nonlinear automorphisms).
- **Two Concrete Structural Findings in Staged Lean Definitions (`exec: false`):**
  1. `ResidueLevels f` (`:2037-2045`) quantifies `bad : Set Q` unrestrictedly, so `p = 2, bad = Set.univ` collapses `ResidueLevels f` cleanly to a pure power-saving total count `#(f(Z^2) cap [-N, N]) = O(N^{1-delta})` (making `PencilArithmetic` strictly easier to prove without mod-`p` residue machinery).
  2. `TwoCovers s t f` is provably incompatible with `ArcPair` (`descent_two_covers` + `no_section`), so `CoverArithmetic` is classically equivalent to `Capture -> ExcludeHigh` — and applying `Capture` directly to `f(x, y) = r + m w^a` fails on `chi(C_r) >= 0` pencils (`(g, s_infty) = (0, 1)` or `(0, 2)` Pell fibrations), which must be eliminated via Abhyankar–Moh–Suzuki / Jung rectification & inert-prime/unit collisions before `Capture`.

### 2. `CONDITIONAL / PARTIAL / NUMERIC` (`CONDITIONAL | SKETCH | NUMERIC`)
- **Both `Row27.PencilArithmetic` and `Row27.CoverArithmetic` remain OPEN (`GAP_OR_UNVERIFIED_INPUT`, `NO_COUNTEREXAMPLE_FOUND` carries zero verification credit):** Unstaged `OAI.NumberTheory.Vojta.Main` (`Capture`), inert-prime `CoreSieve`, low-complexity pencil classification (Stein / Abhyankar–Moh–Suzuki / Lin–Zaidenberg), and `Scheme.{0}` normal-crossings compactifications remain open obligations.

### 3. `HUNCHES & UNEXPLORED BRIDGES` (`HUNCH | HALF-PROOF`)
- `none`

### 4. `FAILED / REFUTED / NEGATIVE REGISTER` (`REFUTED | BARRIER`)
- **Five countermodel axes against `PencilArithmetic` and `CoverArithmetic` failed** against exact Lean definitions; **Direct-`Capture` Barrier on `chi(C_r) >= 0` Pencils:** Do NOT try to apply `Capture` directly to ramified covers `f(x, y) = r + m w^a` on `(g, s_infty) = (0, 1)` or `(0, 2)` Pell fibrations (negative or vertical log canonical bundle).

### 5. `DO-NOT-REDO & KILL CRITERIA`
- Do not spend Lean effort proving non-trivial mod-`p` residue counts for `ResidueLevels` (`bad = Set.univ` reduces it to `O(N^{1-delta})`!), and do not apply `Capture` directly on `chi(C_r) >= 0` pencils in `CoverArithmetic` (rectify `(0,1)`/`(0,2)` first).

---

## Frozen Verbatim Blind Breaker Report (4 Sections, Unedited)

## 1. Scoped Verdicts

- **`Row27.PencilArithmetic`** (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2156-2158`): **`GAP_OR_UNVERIFIED_INPUT`** (on exact staged Lean semantics and proof dependencies due to the unstaged antecedent definitions in `OAI.NumberTheory.Vojta.Main` and external sieve/pencil-classification theorems; **`NO_COUNTEREXAMPLE_FOUND`** for mathematical falsification of the consequent under standard interpretations of `Capture`, carrying zero verification credit).
- **`Row27.CoverArithmetic`** (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2161-2166`): **`GAP_OR_UNVERIFIED_INPUT`** (on exact staged Lean semantics and proof dependencies from `Capture` due to unstaged `OAI.NumberTheory.Vojta.Main` definitions and a log-Kodaira-dimension obstruction on $\chi(C_r) \ge 0$ pencils if `Capture` is applied directly to $f(x, y) = r + m w^a$ without separate elimination; **`NO_COUNTEREXAMPLE_FOUND`** for mathematical falsification under standard interpretations of `Capture`, carrying zero verification credit).

---

## 2. Counterexamples, Loopholes, Quantifier Mismatches, and `UNVERIFIED_EXTERNAL_INPUT` Items

### A. Explicit Counterexamples (`FALSE_STATEMENT` Witnesses)
- None found for either `Row27.PencilArithmetic` or `Row27.CoverArithmetic` under standard mathematical interpretations of the Vojta primitives in `Row27.Capture`.

### B. Structural Loopholes and Quantifier Quirks in Staged Definitions

1. **`ResidueLevels` collapses to a pure total-count power-saving bound via `bad = Set.univ`** (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2037-2045`, `2080-2116`):
   - In `ResidueLevels f`, `bad : Set ℚ` is existentially quantified per height $N$ (`∀ᶠ N : ℝ in atTop, ∃ (p : ℕ) (bad : Set ℚ), ...`) with no requirement that `bad` be proper or tied to critical values/bad reduction.
   - Setting `p = 2` and `bad = Set.univ` makes the per-residue clause (`∀ c < p, ∀ T : Finset ℚ, Levels f N T → (∀ r ∈ T, r ∉ bad ∧ residue D p r = c) → ...` at `DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2044-2045`) vacuously true because `r ∉ Set.univ` forces `T = ∅`.
   - Combined with `residue_few` (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2088-2112`), `ResidueLevels f` is logically equivalent to the existence of $\delta \in (0, 1/4)$ (with $\eta = 4\delta$) such that $\#(f(\mathbb{Z}^2) \cap [-N, N]) = O(N^{1-\delta})$.
   - *Impact on falsification*: Because `ResidueLevels` is in positive position in `PencilArithmetic`, this loophole **weakens** the conclusion (making `PencilArithmetic` strictly easier to satisfy and immune to any flaw in `residue D p r` at `DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2033`), so it does not generate a false statement; however, any candidate counterexample `f` to `PencilArithmetic` must have $\#(f(\mathbb{Z}^2) \cap [0, N]) \neq O(N^{1-\delta})$ for all $\delta > 0$.

2. **`CoverArithmetic` conclusion `TwoCovers s t f` is provably incompatible with its hypotheses** (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:1427-1450`, `1845-1857`, `2161-2166`):
   - `DirectArrow_Tier1_PolynomialValues_Row27_v2.lean` already proves with zero `sorry`s that `s < t → ArcPair s t (liftRat f) → TwoCovers s t f → False`, via `descent_two_covers` (`1849-1857`) composed with `no_section` (`1427-1450`).
   - Consequently, `TwoCovers s t f` is **never** satisfied by any admissible `(s, t, f)`: in classical `Prop`, `CoverArithmetic` (`Capture → ∀ s t f, H(s, t, f) → TwoCovers s t f`) is truth-functionally equivalent under `Capture` to `∀ s t f, ¬H(s, t, f)` (i.e., `ExcludeHigh` on unbounded-below non-`SingleParameter` integer-valued polynomials).
   - *Proof-theoretic gap from `Capture` on $\chi(C_r) \ge 0$ pencils*: If one attempts to prove `CoverArithmetic` constructively by applying `Capture` directly to a smooth normal-crossings compactification $(X_a, \tilde{D}_\infty)$ of the ramified cover $f(x, y) = r + m w^a$:
     - When the general fiber $C_r : f(x, y) = r$ has geometric genus $g = 0$ and $s_\infty = 1$ ($\mathbb{A}^1$-fibration), $X_a \setminus \tilde{D}_\infty \cong \mathbb{A}^2$ over $\overline{\mathbb{Q}}$ has negative log canonical bundle, so `Capture` yields **zero** constraint on $X_a$; instead, `TwoCovers` (or `¬ArcPair`) must be obtained directly via Abhyankar-Moh-Suzuki rectification without `Capture`.
     - When $C_r$ has $g = 0$ and $s_\infty = 2$ with two real places at infinity (Pell/$\mathbb{G}_m$-fibration, e.g., $u^2 - 2v^2$ after a nonlinear $\mathbb{Z}^2$-automorphism), $(K_{X_a} + \tilde{D}_\infty)|_{\text{fiber}_w}$ has degree $2g - 2 + s_\infty = 0$, so $K_{X_a} + \tilde{D}_\infty$ has log Kodaira dimension $\le 1$ (vertical over $w$) while Pell unit orbits can have logarithmic height $h_A(x_n, y_n, n)$ growing faster than $\frac{1}{\varepsilon}\log n$, violating the positive logarithmic excess hypothesis `a * Real.log N - b ≤ h x - (... + ε * B x)` in `Capture` (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2137-2138`). Thus `¬ArcPair` on that branch must come from missing inert-prime values / unit collisions rather than applying `Capture` directly to $X_a$.

3. **Antecedent `Capture` sits in negative position with unstaged definitions** (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2`, `1524-1546`, `2127-2139`, `2156-2166`):
   - Both `PencilArithmetic` and `CoverArithmetic` have the form `Capture → ...`. Without `OAI.NumberTheory.Vojta.Main`, one cannot verify from staged text alone either (a) that `Capture` is non-contradictory (if `Capture` were false due to a specification bug in `OAI.NumberTheory.Vojta.Main`, both implications would hold vacuously even for false consequents) or (b) that `CountingModel`, `HasNormalCrossings`, `IsLine`, `Big`, `Weil`, and `count` in `Scheme.{0}` admit the blown-up surface models required to deduce either consequent from `Capture`.

### C. Mandatory `UNVERIFIED_EXTERNAL_INPUT` Ledger

1. **`UNVERIFIED_EXTERNAL_INPUT` — Unstaged import `OAI.NumberTheory.Vojta.Main`** (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2`, `1517`, `1520`, `1524-1546`, `2119`, `2122`, `2127-2139`, `2179`):
   - *Exact unstaged primitives/propositions*: Definitions of `sp`, `Smooth`, `HasNormalCrossings`, `IsLine`, `Big`, `CountingModel`, `AlgPt`, `Weil`, `logCanonicalBundle`, `FieldOfDefinition`, `FieldOfDefinition.num`, `supp`, `normalizedLogDiscriminant`, `count`, and theorem/axiom `OAI.NumberTheory.Vojta.truncated_height_inequality : TVSpec`.
   - *Affected conclusions*: Exact Lean 4 meaning and non-vacuity/usability of `Row27.Capture` in both `Row27.PencilArithmetic` and `Row27.CoverArithmetic` (as well as `Row27.fromTrusted`).

2. **`UNVERIFIED_EXTERNAL_INPUT` — Upper-bound sieve for inert primes in imaginary quadratic fields** (needed to instantiate `Row27.CoreSieve` in `Row27.ParityLevels`, `DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:1886-1889`, `1992-1998`):
   - *Exact proposition*: For every squarefree integer $d \ge 1$ (or discriminant $-d < 0$ with $d = 4AC - B^2 > 0$) and $S = \{ p \in \mathbb{N} \mid \text{Nat.Prime } p \land p \nmid 2d \land \left(\frac{-d}{p}\right) = -1 \}$, there exists $C \ge 0$ satisfying `CoreSieve S C` (Selberg upper-bound sieve / Landau-Bernays theorem combined with Chebotarev/Dirichlet density $1/2$ for $\mathbb{Q}(\sqrt{-d})/\mathbb{Q}$).
   - *Affected conclusion*: `Row27.PencilArithmetic` (`ParityLevels f` branch for positive-definite quadratic forms and their $\mathbb{Q}$-polynomial pullbacks).

3. **`UNVERIFIED_EXTERNAL_INPUT` — Classification and rectification of low-complexity polynomial pencils on $\mathbb{A}^2_{\mathbb{Q}}$** (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2156-2166`):
   - *Exact propositions*:
     - Stein factorization for $f : \mathbb{A}^2_{\mathbb{Q}} \to \mathbb{A}^1_{\mathbb{Q}}$ reducing non-primitive pencils to `SingleParameter`;
     - Abhyankar-Moh-Suzuki theorem and Jung's theorem on $\text{Aut}(\mathbb{Q}[x, y])$ for $(g, s_\infty) = (0, 1)$ pencils;
     - Lin-Zaidenberg / de-Jung resolution at infinity for $(g, s_\infty) = (0, 2)$ pencils with compact real fibers ($f(\mathbb{Z}^2) \ge 0$ and $\ge N^{1-o(1)}$ values up to $N$), showing every such $f$ factors as $Q \circ \Phi$ for a positive-definite quadratic $Q \in \mathbb{Q}[u, v]$ and $\Phi \in \mathbb{Q}[x, y]^2$.
   - *Affected conclusions*: Both `Row27.PencilArithmetic` (routing $(g, s_\infty) = (0, 2)$ nonsplit fibers to `ParityLevels f` and $(0, 1)$ to `SingleParameter`) and `Row27.CoverArithmetic` (handling $\chi(C_r) \ge 0$ pencils where `Capture` lacks log general type excess).

4. **`UNVERIFIED_EXTERNAL_INPUT` —Embedded resolution of indeterminacy / normal-crossings compactification in `Scheme.{0}` and Vojta level/cover bounds** (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2127-2139`, `2156-2166`):
   - *Exact propositions*: Existence in Lean's `Scheme.{0}` of smooth proper integral models $\pi : X \to \text{sp } \mathbb{Q}$ with normal-crossings boundary `D`, big line bundle `A`, and `CountingModel π` for blown-up pencils $f(x, y) = r$ (when $2g - 2 + s_\infty > 0$, yielding $O(N^{1-\delta})$ levels or uniform mod-$p$ fiber bounds via `Capture` / Bombieri-Pila) and for cyclic ramified covers $f(x, y) = r + m w^a$ (for two coprime exponents $a, b > 1$, plus Hilbert irreducibility / finite-component pigeonhole extraction of polynomial sections `PowerLift`).
   - *Affected conclusions*: `Row27.PencilArithmetic` (`ResidueLevels f` branch) and `Row27.CoverArithmetic` (`TwoCovers s t f` branch).

---

## 3. Checked vs. Unchecked Lines/Definitions and Hardest Countermodel Axes Tested

### A. Checked vs. Unchecked Definitions and Lines

- **Checked verbatim (100% of staged lines)**:
  - `PolynomialValues.lean:1-58`: `BinaryPolynomial` (`13`), `evaluation` (`15`), `integerEvaluation` (`17`), `LandauFew` (`19-20`), `FewIfBelow` (`22`), `SectorPacking` (`29-31`), `sector` (`38-39`), `DegreeTwo` (`41-43`), `FewValues` (`47-48`), `Sectors` (`50-51`), `Statement` (`53-54`), `statement` (`56`).
  - `DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:1-2226`:
    - `15-99`: `Side`, `SignedCounts`, `NonnegativeCounts`, `fewOfNonnegative`, `signedOfNonnegative`, `landau27`.
    - `100-219`: `RealPoly`, `ArcPair`, `SlopePair`, `ExcludeLow`, `ExcludeHigh`, `QuadraticSlope`, `angle27`, `slopeArc`, `up`, `reindexSlope`, `slope27`, `assemble27`, `reduce27`.
    - `226-439`: `RealForm`, `value`, `cone`, `scale`, `Rays`, `Affine`, `scale_mem`, `lower`, `translate_into`, `ray_interval`, `rays_proved`, `affine_proved`, `excludeLow_proved`.
    - `442-596`: `specialize`, `test_curve`, `cone_ext`, `liftRat`, `lifted_value`, `lifted_degree`, `rational_on_cone`, `integral_back`, `integer_on_lattice`.
    - `597-805`: `box`, `box_size`, `cube_index`, `small_box`, `Plane`, `Far`, `AllLevels`, `far_iff`, `far_of_small_witnesses`, `missing_natural`, `SingleParameter`, `quadratic_bound`, `single_parameter_few`, `exists_nontrivial_satisfier`, `exists_counterexample_without_key_hyp`.
    - `808-1312`: `quadratic_coeff_expansion`, `twice_normal_form`, `twice`, `late_positive`, `late_slope`, `determinant_zero`, `NPlane`, `height`, `strip`, `triangle`, `strip_width`, `sum_width`, `triangle_count`, `triangle_mem`, `wedge`, `leading_le`, `pack_upper`, `pack_lower`, `packing_density`, `triangle_capacity`, `axis_positive`, `linear_error`, `rank_one_density`, `quadraticSlope_proved`.
    - `1314-1508`: `clear_values`, `modular_ray`, `ProgressionSection`, `section_line`, `no_section`, `transfer_landau`, `OutsideCount`, `SectionDescent`, `counts_of_outside`, `high_of_descent`.
    - `1524-1551`: `TVSpec`, `TVOne`, `fixedTV` (checked syntactic wrapper in staged file).
    - `1562-1858`: `short_arc`, `eventual_sign`, `sector_tail`, `PowerLift`, `tail_poly_eq`, `powers_cofinal`, `agree_covers`, `unpower`, `real_eval`, `integral_sample`, `section_identity`, `lift_to_progression`, `TwoCovers`, `descent_two_covers`.
    - `1860-2116`: `strip_pairs`, `CoreSieve`, `compare_logs`, `sieve_layer`, `square_sieve`, `Levels`, `ParityLevels`, `parity_few`, `residue`, `ResidueLevels`, `power_landau`, `extend_window`, `residue_few`.
    - `2127-2226`: `Capture`, `capture_of_tv`, `PencilArithmetic`, `CoverArithmetic`, `outside_of_pencils`, `sections_of_covers`, `fromTrusted`, `#print axioms` checks.
- **Unchecked (unstaged external dependency)**:
  - `OAI.NumberTheory.Vojta.Main` imported at `DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:2` (all 13 Vojta definitions + `truncated_height_inequality` referenced at lines `1517-1546`, `2119-2139`, `2179`).

### B. Hardest Countermodel Axes Tested and Why Each Failed to Refute

1. **Zero, constant, rational-constant, and univariate/composite degeneracies (`f = 0`, `f = C q`, `f = (x^2 - 2y^2)^2`) against `PencilArithmetic`**:
   - *Attempt*: Break `ParityLevels` (`0 < u`) or `ResidueLevels` (`D` clearing denominators) using `f = C (1/3)` or Stein compositions `f(x, y) = P(g(x, y))` with indefinite inner polynomial $g(x, y) = x^2 - 2y^2$ and $P(t) = t^2$.
   - *Why it failed*: `SingleParameter Set.univ` (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:725-726`) catches **every** constant `C q` via $p(X) = X^2 + q$ (`p.natDegree = 2 ≥ 2`, evaluated at $i = 0 \in \mathbb{Z}$) and **every** composition $P(g(x, y))$ with $\deg P \ge 2$ and $g \in \mathbb{Q}[x, y]$ by absorbing the common denominator $M$ of $g$'s coefficients into $p(X) = P(X / M)$ and setting $i = M g(x, y) \in \mathbb{Z}$. Moreover, `SingleParameter` cannot miss an irrational inner factorization $P(g)$ over $\mathbb{R}$ when $f \in \mathbb{Q}[x, y]$, because comparing top-degree homogeneous terms in characteristic $0$ forces $g - g(0,0)$ to be a scalar multiple of a polynomial in $\mathbb{Q}[x, y]$.

2. **Inhomogeneous, integer-valued (non-integer-coefficient), and $\mathbb{Q}$-automorphism-twisted quadratics against `ParityLevels`**:
   - *Attempt*: Force odd prime valuations at inert primes or zero values `u = 0` via linear shifts, fractional binomial polynomials $\frac{x(x-1)}{2} + \frac{y(y-1)}{2}$, or non-$\mathbb{Z}^2$-automorphism rational pullbacks $Q(x, y - \frac{1}{3} x^2)$.
   - *Why it failed*: Completing the square on any $D_0 f(x, y) = A x^2 + B x y + C y^2 + E x + F y + G \in \mathbb{Z}[x, y]$ with $d = 4AC - B^2 > 0, A > 0$ yields the exact identity
     $$4 A d D_0 f(x, y) = (d y + L)^2 + d(2 A x + B y + E)^2 + K, \qquad L = 2AF - BE, \; K = d(4AG - E^2) - L^2.$$
     For every $(x, y) \in \mathbb{Z}^2$ where $u := (dy + L)^2 + d(2Ax + By + E)^2 > 0$, any odd prime $p \nmid 2d$ with $\left(\frac{-d}{p}\right) = -1$ divides $u$ to an even power, giving `f(z) = l₀ + r₀ * u` with $l_0 = \frac{K}{4AdD_0}$, $r_0 = \frac{1}{4AdD_0}$. At the at-most-one rational vertex where $u = 0$, a second branch ($k = 2$, $i = 1$) with $u = 1 > 0$, $l_1 = f(z) - 1$, $r_1 = 1$ handles the isolated constant level because `1.factorization p = 0` is even. Rational polynomial pullbacks $\Phi \in \mathbb{Q}[x, y]^2$ simply multiply $D_0$ by $M^2$ where $M$ clears $\Phi$'s denominators. Parabolic quadratics ($4AC - B^2 = 0$) with $f(\mathbb{Z}^2) \ge 0$ must have linear part proportional to $2Ax + By$ (else $f \to -\infty$ on the integer kernel of $2Ax + By$), collapsing to `SingleParameter`.

3. **Polynomials negative on $\mathbb{R}^2$ yet nonnegative on $\mathbb{Z}^2$, asymptotic-value / non-proper pencils, and fractional Puiseux branches**:
   - *Attempt*: Exploit `∀ z : ℤ × ℤ, 0 ≤ integerEvaluation f z` (which does **not** require $f \ge 0$ on $\mathbb{R}^2$) via integrality gaps $y(y - 1) \ge 0$ on $\mathbb{Z}$ (negative at $y = 1/2$), Motzkin/asymptotic fibers $(xy - 1)^2 + x^2$, Pell tubes $(x^2 - 2y^2 + x)^2 + (x^2 - 2y^2)^2$, or cuspidal branches $(y^2 - x^{2k+1})^2 + x$ (where $x \le N$ grows linearly!).
   - *Why it failed*:
     - Along $y(y-1)$-type factors, $f(x, 0) \ge 0$ and $f(x, 1) \ge 0$ for all $x \in \mathbb{Z}$ force $\deg_x \in \{0\} \cup 2\mathbb{N}_{\ge 1}$ on $y \in \{0, 1\}$ ($O(N^{1/2})$ levels), while for $y \notin \{0, 1\}$, $y(y-1) \ge \frac{1}{2}y^2$ pinches the sublevel set to $O(\sqrt{N}\log N)$ points.
     - Along irrational cones $(x^2 - 2y^2)^2 + x^2 \le N$ or hyperbolic asymptotes $(xy - 1)^2 + x^2 \le N$, integrating the cross-sectional width $\frac{\sqrt{N}}{|x| + 1}$ over $|x| \le \sqrt{N}$ gives $O(\sqrt{N}\log N) = O(N^{3/4})$ levels, which satisfies `ResidueLevels` via `bad = Set.univ`, $\eta = 1/2$.
     - Along any genuinely fractional Puiseux branch $y \sim c x^{p/q}$ ($\gcd(p, q) = 1$, $q \ge 2$, $p > q$ after swapping $x \leftrightarrow y$), all $q$ Galois conjugates appear in the minimal polynomial factor $U(x, y) \in \mathbb{Q}[x, y]$, so $|U(x, y)| \le \sqrt{N}$ pinches $|y - c x^{p/q}| \ll \sqrt{N} x^{-p(q-1)/q}$ with $\frac{p(q-1)}{q} \ge \frac{3}{2} > 1$; even with a linear $+ x$ drift on $0 \le x \le N$ as in $(y^2 - x^3)^2 + x$, convex-curve spacing on $y = x^{3/2}$ bounds the total number of integer points by $O(N^{5/6}) = O(N^{1 - 1/6})$, again satisfying `ResidueLevels`.

4. **Hermitian-symmetric complex-conjugate $\mathbb{C}^*$-pencils in $(z, \bar{z}) = (x + iy, x - iy)$ against `PencilArithmetic`**:
   - *Attempt*: Construct a non-rectifiable genus-$0$, $s_\infty = 2$ polynomial $F(z, \bar{z}) \in \mathbb{Q}[x, y]$ of degree $\ge 4$ patterned on Russell's non-rectifiable $\mathbb{C}^*$-fibration $u(uv + 1)$, with complex-conjugate places at infinity so real fibers are compact and `ParityLevels` might fail.
   - *Why it failed*: On the real slice $\mathbb{R}^2$, $|z| = |\bar{z}| = \sqrt{x^2 + y^2}$, so real lattice points $(x, y) \to \infty$ approach only $(z, \bar{z}) = (\infty, \infty)$ in $\mathbb{P}^1 \times \mathbb{P}^1$. If $(\infty, \infty) \notin \overline{C_r}$ ($c_{dd} \neq 0$), then $F(x, y) \asymp (x^2 + y^2)^d$ ($d \ge 2$) admits only $O(N^{1/d}) \le O(N^{1/2})$ lattice points (`ResidueLevels` holds). If $c_{dd} = 0$ with area $\asymp N$, $\overline{C_r}$ must have a real base direction on $L_\infty(\mathbb{R})$, which reduces over $\mathbb{Q}$ by rational polynomial division.

5. **Full-plane, half-plane, and non-convex cones (`t - s ≥ 2π`, `t - s = π`, `π < t - s < 2π`) plus nonlinear automorphisms against `CoverArithmetic`**:
   - *Attempt*:
     - Set $s = 0, t = 2\pi$ so `cone 0 (2*π) = ℤ × ℤ`, or $s = 0, t = \pi$ so `cone 0 π = ℤ × ℕ` (which admits nonlinear polynomial bijections $(x, y) \mapsto (x + P(y), y)$!), or $s = 0, t = 5\pi/4$ (non-convex cone where polynomial paths might enter, exit, and re-enter, or where $f(x, y)$ is $\ge 0$ on three quadrants and unbounded below in the fourth).
   - *Why it failed*:
     - When $t - s \ge 2\pi$, `cone s t = Set.univ`, so `ArcPair s t (liftRat f)` forces `integerEvaluation f z ≥ 0` for all $z \in \mathbb{Z}^2$, contradicting `¬BddBelow (Set.range (integerEvaluation f))` (`CoverArithmetic` is vacuously true).
     - On `cone 0 π = ℤ × ℕ`, although $(x, y) \mapsto (x + P(y), y)$ is a high-degree polynomial bijection of `cone 0 π` onto itself, **no** base quadratic bijection $\mathbb{Z} \times \mathbb{N} \to \mathbb{N}$ exists to compose it with (`determinant_zero` forces $2g(x, y) = a(x + ty)^2 + dx + ey + g_0$, which collides on parallel rational-kernel rays in $\mathbb{Z} \times \mathbb{N}$ by pigeonhole modulo step size).
     - On non-convex cones $\pi < t - s < 2\pi$, `sector_tail` (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:1619-1658`) is completely proved in Lean for arbitrary $s < t$ (decomposing $[s, t]$ inductively into sub-arcs of width $\le \pi$ via `short_arc`), ruling out oscillating polynomial paths.
     - Composing Cantor's quadratic bijection on $\mathbb{N}^2$ with a nonlinear $\Phi \in \text{Aut}(\mathbb{Z}^2)$ cannot preserve any `cone s t` ($s < t$): by Jung's theorem, the top-degree homogeneous parts of $\Phi$ are proportional to a single power $L(x, y)^d$, collapsing all rays of `cone s t` asymptotically onto one line and destroying surjectivity/density in $\mathbb{N}^2$.

---

## 4. Sharp Concrete Polynomial Stress Tests (Algebraic Proofs)

### Test 1 (`PencilArithmetic` — `ParityLevels` Forced Branch): Quartic Rational-Coefficient / Half-Integer Pullback
Let
$$f_1(x, y) = \frac{x(x - 1)}{2} + \frac{(3 y - x^2)^2}{9} \in \mathbb{Q}[x, y] \qquad (\text{totalDegree } = 4).$$
1. **Admissibility (`∀ z, 0 ≤ integerEvaluation f₁ z`)**: For every $(x, y) \in \mathbb{Z}^2$, $x(x - 1)$ is a product of consecutive integers so $\frac{x(x-1)}{2} \ge 0$, and $\frac{(3y - x^2)^2}{9} \ge 0$; hence $f_1(x, y) \ge 0$.
2. **`¬SingleParameter Set.univ (value (liftRat f₁))` and `¬ResidueLevels f₁`**: Restricting to $x = 3k$, $y = 3k^2 + u$ with $(k, u) \in \mathbb{Z}^2$ gives
   $$f_1(3k, 3k^2 + u) = \frac{3k(3k - 1)}{2} + u^2 = \frac{(6k - 1)^2 + 8 u^2 - 1}{8},$$
   which hits $\asymp \frac{N}{\sqrt{\log N}}$ distinct integers in $[0, N]$ (by Bernays' theorem on primes split in $\mathbb{Q}(\sqrt{-2})$ modulo $24$; tagged `UNVERIFIED_EXTERNAL_INPUT` as a literature lower bound, though `¬SingleParameter` also follows directly from `single_parameter_few` giving $O(\sqrt{N})$). This simultaneously excludes `SingleParameter` ($O(\sqrt{N})$) and `ResidueLevels` ($O(N^{1-\eta/4})$), **forcing** `ParityLevels f₁`.
3. **Exact algebraic satisfaction of `ParityLevels f₁`**: For every $(x, y) \in \mathbb{Z}^2$,
   $$72 \, f_1(x, y) + 9 = 36 x(x - 1) + 9 + 8(3y - x^2)^2 = (6x - 3)^2 + 2(6y - 2x^2)^2 =: u(x, y).$$
   - Because $6x - 3 \equiv 3 \pmod 6$, $6x - 3 \neq 0$ for all $x \in \mathbb{Z}$, so $u(x, y) \ge 9 > 0$ everywhere on $\mathbb{Z}^2$ (requiring only $k = 1$ affine map, $l_0 = -\frac{1}{8}$, $r_0 = \frac{1}{72}$, and $u(x, y) = 72 f_1(x, y) + 9 \le 81 \max(1, |f_1(x, y)|)$, so $A = 81 \ge 1$).
   - Let $S = \{ p \in \mathbb{N} \mid \text{Nat.Prime } p \land (p \bmod 8 = 5 \lor p \bmod 8 = 7) \}$. For every $p \in S$, $p$ is odd, $p \nmid 2$, and $\left(\frac{-2}{p}\right) = -1$. Writing $6x - 3 = p^a U_0$ and $6y - 2x^2 = p^b V_0$ with $p \nmid U_0$ (note $6x - 3 \neq 0$) and $p \nmid V_0$ (when $6y \neq 2x^2$): if $a = b$, $U_0^2 + 2 V_0^2 \not\equiv 0 \pmod p$ since $-2$ is a nonresidue mod $p$, so $v_p(u) = 2a$; if $a < b$ (or $6y = 2x^2$), $v_p(u) = 2a$; if $b < a$, $v_p(u) = 2b$. In all cases `Even ((u(x, y)).factorization p)` holds unconditionally. (Only `CoreSieve S C` remains an `UNVERIFIED_EXTERNAL_INPUT`.)

### Test 2 (`PencilArithmetic` — `ResidueLevels` Forced Branch, Negative on $\mathbb{R}^2$ yet Nonnegative on $\mathbb{Z}^2$): Sextic Genus-2 Mordell Pencil
Let
$$f_2(x, y) = (y^2 - x^3)^2 + x \in \mathbb{Q}[x, y] \qquad (\text{totalDegree } = 6).$$
1. **Negative on $\mathbb{R}^2$ yet `∀ z : ℤ × ℤ, 0 ≤ integerEvaluation f₂ z`**:
   - On $\mathbb{R}^2$: $f_2\!\left(-\frac{1}{2}, 0\right) = \left(0 - \left(-\frac{1}{8}\right)\right)^2 - \frac{1}{2} = -\frac{31}{64} < 0$.
   - On $\mathbb{Z}^2$: If $x \ge 0$, $(y^2 - x^3)^2 + x \ge 0$. If $x \le -1$ ($x \in \mathbb{Z}$), let $k = -x \ge 1$; then $y^2 - x^3 = y^2 + k^3 \ge k^3 \ge k \ge 1$, so $(y^2 - x^3)^2 + x \ge k^6 - k = k(k^5 - 1) \ge 0$.
2. **Algebraic proof of `¬SingleParameter Set.univ (value (liftRat f₂))`**:
   - Suppose $p \in \mathbb{R}[X]$ has $d = p.\text{natDegree} \ge 2$ and $f_2(\mathbb{Z}^2) \subseteq p(\mathbb{Z})$.
   - Since $f_2(t^2, t^3) = t^2$ for all $t \in \mathbb{N}$, $\{0^2, 1^2, \dots, M^2\} \subseteq p(\mathbb{Z}) \cap [0, M^2]$. By `quadratic_bound` (`DirectArrow_Tier1_PolynomialValues_Row27_v2.lean:728-753`) / leading-term growth $|p(x)| \ge c|x|^d - C_0$, $\#(p(\mathbb{Z}) \cap [0, M^2]) = O(M^{2/d})$, forcing $d = 2$ (and positive leading coefficient).
   - Interpolating $p(X) = \alpha X^2 + \beta X + \gamma$ at distinct integers $i_0, i_1, i_2 \in \mathbb{Z}$ with $p(i_0) = 0 = f_2(0, 0)$, $p(i_1) = 1 = f_2(1, 1)$, $p(i_2) = 4 = f_2(4, 8)$ forces $\alpha, \beta, \gamma \in \mathbb{Q}$. Writing $p(X) = \frac{A X^2 + B X + C}{D}$ ($A, D \in \mathbb{N}_{>0}$, $B, C \in \mathbb{Z}$) and $K = B^2 - 4AC \in \mathbb{Z}$, every $t \in \mathbb{N}$ has $i_t \in \mathbb{Z}$ with
     $$(2 A i_t + B)^2 = 4 A D t^2 + K.$$
   - If $K \neq 0$, choose any prime $q \ge 5$ with $q \nmid 4 A D K$. Over $\mathbb{F}_q$, the smooth affine conic $U^2 - 4 A D T^2 = K$ has at most $q + 1$ points $(T, U) \in \mathbb{F}_q^2$; at most $2$ satisfy $U = 0$, and the rest pair as $(T, \pm U)$, so at most $2 + \frac{q - 1}{2} = \frac{q + 3}{2} < q$ residues $T \in \mathbb{F}_q$ make $4 A D T^2 + K$ a square mod $q$. Picking $t \in \{0, \dots, q-1\}$ outside this set contradicts $(2 A i_t + B)^2 \equiv 4 A D t^2 + K \pmod q$.
   - Hence $K = 0$. Setting $t = 1$ gives $4 A D = (2 A i_1' + B)^2 = m^2$ ($m \in \mathbb{N}_{>0}$), so $p(i) = \left(\frac{2 A i + B}{m}\right)^2$ is always a rational square, forcing every integer in $p(\mathbb{Z})$ to be a perfect integer square — contradicting $f_2(2, 3) = (3^2 - 2^3)^2 + 2 = 3 \in f_2(\mathbb{Z}^2)$.
3. **Routing in `PencilArithmetic`**: The general fiber $(y^2 - x^3)^2 + x = r$ (parameterized via $s = y^2 - x^3 \implies x = r - s^2 \implies y^2 = (r - s^2)^3 + s$) is a smooth affine hyperelliptic sextic of geometric genus $g = 2$. By convex-curve lattice-point spacing on $|y - x^{3/2}| \le \sqrt{N} x^{-3/2}$ for $0 \le x \le N$ (or conditionally via `Capture` / Hall's bound $|y^2 - x^3| \gg_\varepsilon x^{1/2 - \varepsilon}$), $\#(f_2(\mathbb{Z}^2) \cap [0, N]) = O(N^{5/6})$, satisfying `ResidueLevels f₂` with $D = 1$, $\eta = \frac{1}{3}$ ($1 - \frac{\eta}{4} = \frac{11}{12} > \frac{5}{6}$).

---

```yaml
completion_record:
  proved: "[implication | independent_audit | class] Blind Carbon breaker inspected 100% of DirectArrow_Tier1_PolynomialValues_Row27_v2.lean (2,226 lines) and PolynomialValues.lean: zero counterexamples found; proved ResidueLevels collapses via bad=Set.univ to O(N^(1-delta)) and identified the chi(C_r)>=0 direct-Capture barrier in CoverArithmetic; Python-verified f_1 and f_2."
  open_assumptions: "Row27.PencilArithmetic and Row27.CoverArithmetic remain open (NO_COUNTEREXAMPLE_FOUND carries zero verification credit); unstaged OAI.NumberTheory.Vojta.Main, inert-prime CoreSieve, pencil rectification, and Scheme.0 compactification remain open."
  hunches: "none"
  refuted: "Five countermodel axes against PencilArithmetic/CoverArithmetic failed; applying Capture directly to chi(C_r)>=0 pencils ((0,1) A^1-fibrations and (0,2) Pell fibrations) is blocked by non-big log canonical bundle."
  do_not_redo: "Do not build mod-p residue machinery for ResidueLevels (use bad=Set.univ -> O(N^(1-delta))), and do not invoke Capture directly on chi(C_r)>=0 pencils in CoverArithmetic."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "MEDIUM — confirms Row 27 avoids Row19.Supply-style false binders, simplifies ResidueLevels to pure power-saving count, and maps exact chi(C_r)>=0 rectification needed for CoverArithmetic."
  audit_needed: "none (standalone blind breaker; OAI.NumberTheory.Vojta.Main already kernel-replayed in trusted_imports)."
  next_attack: "Use bad=Set.univ simplification if formalizing Row 27; prioritize Track 2 unifying theory, Wall 1 exists_price/OBS-W1-PRICE, and Row 31 PersistentCover."
  deliverables_sha256:
    report: "attacks/wave-23/carbon_w23_r27_pencil_cover_breaker.md detached"
    verifier: "none"
    inbox: "none"
```
