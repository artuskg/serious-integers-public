# Neutral Blind Specification Audit Report (`C1`: `Frozen.Statement`)

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## 1. Packet Integrity and Audit Scope

The staged packet at [path withheld] was verified read-only prior to inspection:

- `SHA256SUMS`: `fdf261b66292cdfa35aa712a92b32ca1917215ab2b9020d01a0814b89450fd8d` (matches expected digest)
- `CLAIM.md`: `cdb35a78c94abca74aa9334bd377928295a678e8a473be89e4e3c2c28af62cc9`
- `Frozen.lean`: `8f5df78574b683a8ff78fc9d642e74aaac3758604d454f5383e28ca2482711c5` (matches expected digest)
- `TYPES.txt`: `13af12530bc2b8c0d22eba44bd362260c3a2a2ffe6f46fba4826c7d4b1c724f7`
- `bin/memcap.py`: `d9c8812a6944b44bddc4a5ca7f6d069973272a23f8422b52bbb3a8165845d706`

Only files inside the staged packet directory were read. Static inspection of `Frozen.lean` and `TYPES.txt` confirms:

1. **No outside premises or escape hatches:** `Frozen.Statement : Prop` is a closed proposition with no universe parameters, no section `variable` hypotheses, and zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, or `extern`.
2. **Import closure header:** None of the four excluded modules (`OAI.Hierarchy.Descent`, `OAI.Hierarchy.PrimeFlats`, `OAI.Hierarchy.PaperBounds`, `OAI.Hierarchy.SeparationFromFlats`) is imported in `Frozen.lean`.
3. **Universe and sort discipline:** Finite fields (`F : Type`), price fields (`K : Type`), party sets (`I : Type`), and common alphabets (`A : Type`) live in `Type` (`Type 0`), while `Frozen.specification.{u} : Frozen.Statement ↔ Frozen.StatementAt.{u}` proves equivalence with the universe-polymorphic $D \le 2$ flat assertion across every `Type u`. All heights (`h`), dimensions (`D`, `k`), budgets (`M`), arities (`k`, `p`, `e`), and counts (`d`, `t`) are `ℕ`.

---

## 2. Clause-by-Clause Alignment (`CLAIM.md` vs. `Frozen.Statement`)

`Frozen.Statement` (`Frozen.lean:145–150`, `TYPES.txt:154–160`) is the five-conjunct closed proposition:

```lean
Normalization ∧
(∀ (p : ℕ) [Fact p.Prime], ¬ CrossingBuilt p →
  HasNonTreeWireMetric (ZMod p) ∧ HasSpectralFlat (ZMod p) 2) ∧
(∀ (F : Type) [Field F] (D : ℕ), D ≤ 2 → HasSpectralFlat F D) ∧
(∀ (F : Type) [Field F] [Fintype F], Restricted F) ∧
(Original ↔ SparseObligation)
```

### Clause 1 — Normalization (`CLAIM.md` item 1; `Frozen.lean:30–58`)

- **Domain and quantifiers:** `Normalization` quantifies universally over `∀ (K I : Type) [Field K] [Fintype I] [DecidableEq I] [Nonempty I], 2 ≤ Fintype.card I → ...`. Every `I : Type` with `[Fintype I]` and `2 ≤ Fintype.card I` admits `Classical.decEq I` and `Nonempty I` (`0 < 2 ≤ card I`), and `Stock K I` does not narrow over particular `DecidableEq I` choices, so the implicit class binders neither weaken nor narrow the claim.
- **Binary diagonal scale:** `binaryScale u` evaluates `u` on `st (fun x : I → Bool => ind (∀ i j, x i = x j))`, the binary diagonal tensor on all parties `I`.
- **Zero-scale and nonzero-scale forward laws:**
  - `binaryScale u = 0 → ∀ T : Stock K I, u T = 0` forces identically zero stock price.
  - `binaryScale u ≠ 0 → ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop), ∀ T : Raw.{0} I K, (φ.val (ofRaw T) : ℝ) = rawValue u T`. Note `∃ φ` precedes `∀ T : Raw.{0} I K`, so a single normalized restriction-monotone semiring point serves all raw tensor formats.
  - `rawValue u T` tests `if T.coeff = 0 then 0` first (avoiding GLN's stock-1 convention on the zero array) and otherwise returns `(2 : ℝ) ^ (u (st (pad T)) / binaryScale u)`. Here `pad T` uses `Function.extend (fun x i => (⟨i, x i⟩ : Σ j, T.Leg j)) T.coeff 0`; because `x ↦ (i ↦ ⟨i, x i⟩)` is injective into `I → Σ j, T.Leg j`, `pad T` agrees with `T.coeff` on the embedded product of legs and vanishes everywhere outside it.
- **Converse law:** `∀ φ (c : ℝ), 0 ≤ c → ∃ u : Stock K I → ℝ, IsMonotoneAdditiveOnTensorsPrice u ∧ ∀ (A : Type) [Fintype A] (f : (I → A) → K), u (st f) = rawLogPrice φ c (common f)`. One GLN price `u` works uniformly across all finite common alphabets `A` and arrays `f`.

### Clause 2 — Flats (`CLAIM.md` item 2; `Frozen.lean:145–162`)

- **Prime implication:** `∀ (p : ℕ) [Fact p.Prime], ¬ CrossingBuilt p → HasNonTreeWireMetric (ZMod p) ∧ HasSpectralFlat (ZMod p) 2`. Since `Fact p.Prime` is a one-field `Prop` wrapper around `Nat.Prime p`, `[Fact p.Prime]` is strictly equivalent to `p.Prime → ...` while supplying the `Field (ZMod p)` typeclass instance. Furthermore, `TYPES.txt:336` confirms `RamanujanBound.HardFields.not_crossingBuilt : ∀ (p : ℕ) [Fact (Nat.Prime p)], ¬ CrossingBuilt p` is present in the environment, so the antecedent `¬ CrossingBuilt p` is true for every prime `p` (never vacuous).
- **All fields and universes for $D \le 2$:** `Statement` directly asserts `∀ (F : Type) [Field F] (D : ℕ), D ≤ 2 → HasSpectralFlat F D` (covering $D \in \{0, 1, 2\}$), and `theorem specification.{u} : Statement ↔ StatementAt.{u}` (`Frozen.lean:157–162`) gives a complete kernel-checked proof of equivalence with `∀ (F : Type u) [Field F] (D : ℕ), D ≤ 2 → HasSpectralFlat F D` via `not_crossingBuilt`, `HasSpectralFlat.of_prime_fields`, and `HasSpectralFlat.of_le`.

### Clause 3 — Restricted Descent (`CLAIM.md` item 3; `Frozen.lean:121–143, 149`)

- **No spectral family premise:** `Statement` asserts `∀ (F : Type) [Field F] [Fintype F], Restricted F` unconditionally over every finite field `F : Type`.
- **Constants and quantifiers:** `a : ℝ := 1/2` (`(1 : ℝ) / (2 : ℝ) = 0.5`), `C : ℝ := 524416`, `0 < a ∧ a < 1 ∧ 0 < C`, and `∀ᶠ h : ℕ in atTop` ("for all sufficiently large $h$"), with `d := h^2` satisfying `0 < d ∧ (d : ℝ) ≤ C * (h : ℝ)^2` (forcing $h \ge 1$ in the active filter tail).
- **Inputs and definitional counts:** Quantifies over `∀ M : ℕ, 2^h ≤ M → M ≤ (2^h)^2 → ∀ {k p : ℕ} (X : Approximation F k p), 10 * (X.size + 1) ≤ M` (covering all arities $k, p \in \mathbb{N}$, including $k = 0$). Kernel `change` steps in `trialPortCard`, `trialSize`, `emptyAgreement`, and `boundary` certify the definitional unfoldings:
  - `Port p X.width` $= \text{Fin } p \oplus ((\Sigma i : \text{Fin } k, \text{Fin } (X.\text{width } i)) \times \text{Bool})$, so $e = \text{Fintype.card}(\text{Port } p\ X.\text{width}) = p + 2\sum_{i < k} X.\text{width}(i)$ counts all public data bits plus both signs of every catalyst bit.
  - $z = X.\text{network.cells} + X.\text{network.internal}$ counts cells plus hidden bits, and $X.\text{size} = z + e$ definitionally.
  - $s = (M : \mathbb{R}) / (h : \mathbb{R})^{1/2} + (e : \mathbb{R})$, where `(h : ℝ)^(1/2 : ℝ) = Real.sqrt (h : ℝ)` holds identically in Mathlib (`Real.sqrt_eq_rpow`, verified at `Frozen.lean:336`).
- **Three-way guard and host delivery:**
  - `Guard (1/2) h M e z` unfolds to `(2 : ℝ)^e ≤ (M : ℝ) * Real.sqrt h ∨ (M : ℝ)/10 ≤ s ∨ (z : ℝ) ≤ s`.
  - `Delivery` orders quantifiers as `∃ t : ℕ, ∀ Y : Approximation F k (Tagged.pins h h), ∃ H : Host F k (d*p) (Sockets os), ...` with `os = List.replicate t (CollapseOracle.tagCall h Y)`—choosing one call count `t` before the replacement `Y`, then producing an open host `H` of `hostSize H ≤ C * d * s` (charging cells, hidden bits, all public ports, and all $t \cdot \text{Tagged.pins } h\ h$ call sockets) whose contraction `exactValue os H` against the exact `Tag(h,h)` tables agrees with `independentCopies d X` on widths and every labelled coefficient (`Agrees`).

### Clause 4 — Sparse Criterion (`CLAIM.md` item 4; `Frozen.lean:62–119, 150`)

- **Exact biconditional, neither side asserted separately:** `Statement` asserts `Original ↔ SparseObligation` where `SparseObligation` is `∀ (F : Type) [Field F] [Fintype F], NonlinearExpanders.SpectralFamily F → r5Sparse F`. Neither `Original` nor `SparseObligation` is an unconditional conjunct of `Statement`.
- **`Original` (six-part conjunction):**
  1. `Normalization`
  2. `∀ (p : ℕ) [Fact p.Prime], ¬ CrossingBuilt p → HasNonTreeWireMetric (ZMod p) ∧ HasSpectralFlat (ZMod p) 2`
  3. `∀ (F : Type) [Field F] [Fintype F], NonlinearExpanders.SpectralFamily F → CollapseOracle.Descent F`
  4. `∀ (F : Type) [Field F] [Fintype F], NonlinearExpanders.SpectralFamily F → PolynomialDescent F`, where `PolynomialDescent F` requires `∃ a C : ℝ, 0 < a ∧ a < 1 ∧ 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ C * (h : ℝ)^2 ∧ ...` (`d` fixed per height `h` before `M, k, p, X`) with the exact unguarded `Delivery` conclusion at cost `C * d * ((M : ℝ)/(h : ℝ)^a + e)`.
  5. `∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 0 < k → HasSpectralFlat F k → HasSpectralFlat F (k+1)` (positive-dimensional succession).
  6. `∀ (p : ℕ) [Fact p.Prime], ¬ CrossingBuilt p → ∀ D : ℕ, HasSpectralFlat (ZMod p) D` (all dimensions over each prime field).
- **`r5Sparse F`:** Asks for `∃ a C : ℝ, 0 < a ∧ a ≤ 1/2 ∧ 1 ≤ C ∧ ∀ᶠ h : ℕ in atTop, ∃ d : ℕ, h^2 ≤ d ∧ (d : ℝ) ≤ C * (h : ℝ)^2` (with `d` chosen once per height `h` before `M`, `e`, and `X : BitNetwork F e`), such that under `2^h ≤ M ≤ (2^h)^2`, `10 * (X.cells + X.internal + e + 1) ≤ M`, `(M : ℝ) * Real.sqrt h < (2 : ℝ)^e`, and `(M : ℝ)/(h : ℝ)^a + e < ((X.cells + X.internal : ℕ) : ℝ)`, `r5Circuit h (C * d * ((M : ℝ)/(h : ℝ)^a + e)) (r5Copies d X)` holds.
  - `r5Copies d X` computes `∏ i : Fin d, X.eval (fun j => x (finProdFinEquiv (i, j)))`, the product of `X.eval` on `d` disjoint `e`-bit words.
  - `r5Eval h t N feed x` computes `∑ y, N.weight x y * ∏ i, Tagged.coeff F h h (fun j => (feed i j).read y x)`, where Lean's distinct pin/internal types (`Fin p` vs. `Fin N.internal`) enforce that `y` ranges over hidden assignments and `x` is the public input, and `feed i j : BitSource N.internal p` reads constants, public pins, or hidden bits.
  - `r5Circuit` charges `((N.cells + N.internal + t * Tagged.pins h h : ℕ) : ℝ) ≤ cost`.

---

## 3. Targeted Adversarial Attack Vectors

| Attack Vector | Audit Finding |
| :--- | :--- |
| **Casts & truncated division** | Every `/` in `Frozen.lean` (`rawValue`, `PolynomialDescent`, `r5Sparse`, `Guard`, `Restricted`, `Installed`, `r7`) operates on `ℝ` (`HDiv.hDiv.{0,0,0}`). In particular, `let a : ℝ := 1/2` in `Restricted`, `a ≤ 1/2` in `r5Sparse`, `(M : ℝ)/10`, `(M : ℝ)/(h : ℝ)^a`, `stdNormalQuantile (2 / 3)`, and `(1097 : ℝ) / 500` are all real divisions, confirmed by `TYPES.txt`. |
| **Truncated `ℕ` subtraction** | There is **zero** `ℕ` subtraction anywhere in `Frozen.lean`. The only `-` operations in non-comment code occur in `Installed` (`min (D - 2*k*d) S - 2*k*t`), where `D, S : ℝ` force exact real subtraction, while the installed size equation `(install os H).size + t * Tagged.pins h h = hostSize H + t * Y.size` uses additive form alongside `t * Tagged.pins h h ≤ hostSize H`. |
| **Quantifier order & uniformity** | `φ` in `Normalization` is uniform across all `T : Raw.{0} I K`; `u` in the converse is uniform across all finite alphabets `A` and arrays `f`; `(a, C)` in `PolynomialDescent` and `r5Sparse` depend only on `F`; `d` is fixed at each height `h` before `M` and `X`; `t` in `Delivery` is fixed before `Y`. |
| **Vacuous hypotheses** | `¬ CrossingBuilt p` is inhabited for all primes `p` via `not_crossingBuilt`. Both the guarded domain of `Restricted` and the complementary sparse expensive domain of `r5Sparse` (`10(z+e+1) ≤ M`, `M√h < 2^e`, `M/h^a + e < z`) are provably non-empty for every `a ∈ (0, 1/2]` and all sufficiently large `h`. |
| **Consumer & adapter wiring** | `theorem adapter : Statement → Consumer` (`Frozen.lean:513–520`) is kernel-checked and feeds `Statement` into all four clauses of `Consumer`: (1) normalized spectral point with `T.coeff ≠ 0 → 1 ≤ φ.val (ofRaw T)`, (2) unconditional jointly convex spectral planes over every `ZMod p` (eliminating `¬ CrossingBuilt p` via `not_crossingBuilt`), (3) `Installed F` tag-installation size and gap law (with explicit `0 < k`, `0 ≤ D`, `X.PointwiseGap f D`, and `Y.Gap` hypotheses), and (4) `SparseObligation → OriginalConsumer` (yielding `UnboundedPrimeFieldFlats`, `HasPointwiseCollapse`, `VF F ⊂ VBP F ⊂ VP F ⊂ VNP F`, and `formalOmega F 1 1 1 ≥ 2 exp(Φ⁻¹(2/3)²/2) > 1097/500`). |

---

## 4. Control and Custom Instance Verification

All checks were executed independently in `verify_spec.py` under `memcap.py` (`--limit-mb 4000 --timeout-s 600`) with both `python3 -B` (`__debug__=True`) and `python3 -B -O` (`__debug__=False`), passing 984 non-`assert` checks in each mode:

1. **Given Satisfier (`satisfier`, `trialRun`, `slotTest` at $p = 3$, $h = 5$, $M = 60$):**
   - `trial (ZMod 3)` has $k = 1, p = 1, \text{width}(0) = 1 \implies e = 3$ public ports, $\text{cells} = 1, \text{internal} = 1 \implies z = 2$, $\text{size} = 5$.
   - $2^5 = 32 \le 60 \le 1024 = (2^5)^2$ and $10(5 + 1) = 60 \le 60$ (fits tightly).
   - Summing over the free hidden bit gives $\text{coeff}(\text{false}) = 0$, $\text{coeff}(\text{true}) = 2 \ne 0 \in \mathbb{F}_3$, and for $d = 2$ independent copies $\text{coeff}(\text{all-true}) = 2^2 \equiv 1 \pmod 3$.
   - At $h = 5, d = 25$: `Guard (1/2) 5 60 3 2` holds ($z = 2 \le s = 60/\sqrt{5} + 3 \approx 29.8328$), and the zero-call `emptyHost` ($t = 0$) for 25 copies has $\text{hostSize} = 125 \le 524416 \cdot 25 \cdot s \approx 3.911 \times 10^8$.
   - At $h = 5$: $\text{Tagged.pins}(5, 5) = 2^5(5 + 2 \cdot 5) = 480$; `exactWeight` evaluates to `1` on `slotBits id` and `0` on `slotBits (fun _ => 0)` independently of `Y.coeff` (even for `Y ≡ 0`).
2. **Given Excluded Cases (`excluded`, `excludedNetwork`):**
   - Composite `bad = 4` fails `Nat.Prime 4`, refuting `Hyp 4`.
   - Budget `M = 59` fails `10 * (5 + 1) ≤ 59`, refuting `Fits (ZMod 3) 59`.
   - Constant-`1` `tableApprox` (omitting the second hidden history) yields `1 ≠ 2` in `ZMod 3` on the all-true assignment, refuting `Agrees`.
3. **Given Boundary Cases (`primeBoundary`, `boundary`):**
   - At $p = 2, h = 5, M = 60$: `Hyp 2`, `SquarePrice 2`, and exact budget boundary `10 * (size + 1) = 60` hold, while characteristic $2$ annihilates the doubled hidden-bit sum ($\text{coeff}(\text{true}) = 0 \in \mathbb{F}_2$).
   - `edgeInput` over $\mathbb{F}_3$ at $h = 256, M = 2^{256}$ (lower interval endpoint), $k = 0, p = 260 \implies e = 260$, $z = 2^{252} + 261$: exact rational arithmetic confirms $10(z + e + 1) = 10 \cdot 2^{252} + 5220 < 2^{256} = M$, exact lookup boundary $2^{260} = 2^{256} \cdot 16 = M\sqrt{h}$, and strict failure of both $M/10 \le s$ ($2^{252} + 260 < 1.6 \cdot 2^{252}$) and $z \le s$ ($2^{252} + 260 < 2^{252} + 261$).
4. **Custom Instances (our own):**
   - **Unguarded sparse complement instance ($F = \mathbb{F}_5$, $h = 256$, $M = 2^{256}$, $k = 1$, $\text{width} = [2]$, $p_{\text{data}} = 257 \implies e = 261$, $\text{internal} = 1$, $\text{cells} = 2^{252} + 261 \implies z = 2^{252} + 262$):** Still satisfies $10(\text{size} + 1) = 10 \cdot 2^{252} + 5240 \le M$, but increasing $e$ from $260$ to $261$ and $z$ to $2^{252} + 262$ causes **all three** disjuncts of `Guard (1/2)` to fail strictly ($2^{261} > M\sqrt{256}$, $s = 2^{252} + 261 < M/10$, and $s < z$), while **all three** premises of `r5Sparse` at $a = 1/2$ hold strictly (along with a second check at $a = 1/8, h = 64^8$). This confirms `Restricted` does not overclaim unguarded descent and `r5Sparse` is non-vacuous on the exact complement of `Guard`.
   - **1-call `r5Eval` / `Tag(1,1)` and `Installed` gap/size check + asymmetric `pad` check:** Verified a concrete $t = 1$ `Tag(1,1)` ($\text{pins}(1,1) = 6$) circuit over $\mathbb{F}_5$ where the tag switch filters a hidden bit $y_0 = x_1$, checked `Installed`'s real-valued gap formula $\min(D - 2kd, S) - 2kt = -6.5 < 0$ when $D = 3.5 < 2kd = 8$ (confirming no `ℕ` truncation), verified 2-party asymmetric-leg `pad` ($|\text{Leg } 0| = 2, |\text{Leg } 1| = 3 \implies 5 \times 5$ disjoint-union array) against `rawValue` and `rawLogPrice`, and bracketed $2\exp(\Phi^{-1}(2/3)^2/2) > 2.1944 > 1097/500$.
