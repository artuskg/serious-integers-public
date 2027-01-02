# Specification Alignment Report: C1 (Logarithmic Energy of Distinct Points in the Plane)

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## 1. Executive Summary

`Frozen.Statement` in `Frozen.lean` (verified against `TYPES.txt`) is **specification-aligned** (`spec_aligned`) with `CLAIM.md` — neither weaker nor narrower — and feeds `Frozen.Consumer` directly via the kernel-checked theorem `Frozen.adapter : Frozen.Statement → Frozen.Consumer`.

Packet custody check:
- `SHA256SUMS` manifest digest: `ef9e996f8281d4ec44166e64747aeae7dbe2ea8ddd3247255688faf664707268` (matches expected digest).
- Member digests verified (`CLAIM.md`, `Frozen.lean`, `TYPES.txt`: all `OK`).

---

## 2. Clause-by-Clause Alignment (`CLAIM.md` vs `Frozen.lean` / `TYPES.txt`)

| `CLAIM.md` Clause | `Frozen.lean` / `TYPES.txt` Formalization | Alignment Analysis |
| :--- | :--- | :--- |
| Borel probability measure $\mu$ on $\mathbb{C}$ | `μ : MeasureTheory.Measure ℂ`, `prob : IsProbabilityMeasure p.μ` | Canonical `MeasurableSpace ℂ` from `Mathlib.MeasureTheory.Measure.Lebesgue.Complex` fixes `borel ℂ` (`BorelSpace ℂ`). Because Mathlib `Measure` carries `trim_le` (`μ.trim = μ`), `Measure ℂ` with `μ Set.univ = 1` is in exact bijection with Borel probability measures on $\mathbb{C}$. |
| Atomless | `diffuse : NullSingletonClass p.μ` | Unfolds to `∀ z : ℂ, p.μ {z} = 0`. On the Polish space $\mathbb{C}$, any finite Borel measure is inner regular on compact sets, so having no point masses ($\mu(\{z\}) = 0$) is equivalent to having no measure-algebra atoms. |
| Compactly supported | `compact : ∃ K : Set ℂ, IsCompact K ∧ ∀ᵐ w ∂p.μ, w ∈ K` | Since $\mathbb{C}$ is second-countable and Hausdorff, $\operatorname{supp}(\mu)$ is closed and $\mu(\mathbb{C} \setminus \operatorname{supp}(\mu)) = 0$. If $\operatorname{supp}(\mu)$ is compact, $K = \operatorname{supp}(\mu)$ witnesses `compact`; conversely, any compact $K$ with $\mu(K^c) = 0$ is closed, so $\operatorname{supp}(\mu) \subseteq K$ is compact. |
| $\forall w \in \mathbb{C}$, $t \mapsto \log\|w - t\|$ is $\mu$-integrable | `finiteLog : ∀ w : ℂ, Integrable (fun t ↦ Real.log ‖w - t‖) p.μ` | `‖w - t‖` is the complex modulus $|w - t|$, and `Real.log` is the natural logarithm on $(0, \infty)$. Since `t ↦ Real.log ‖w - t‖` is Borel measurable, Mathlib's `Integrable` (`AEStronglyMeasurable ∧ HasFiniteIntegral`) is equivalent to $\int |\log|w - t||\,d\mu(t) < \infty$ for all $w \in \mathbb{C}$. |
| Finite potential $V(w) = \int \log\|w - t\|\,d\mu(t)$ is continuous; $I = \int V\,d\mu$ | `potential μ w := ∫ t, Real.log ‖w - t‖ ∂μ`, `cont : Continuous (potential p.μ)`, `energy μ := ∫ w, potential μ w ∂μ` | Under `finiteLog`, `potential μ w` is a genuine finite Lebesgue/Bochner integral at every $w \in \mathbb{C}$. Under `prob`, `compact`, and `cont`, `potential μ` is continuous and $\mu$-a.e. bounded (bounded on compact $K$), hence automatically `Integrable` with respect to the finite measure $\mu$; `energy μ` never hits Bochner integration's non-integrable zero fallback. |
| $A : \mathbb{C} \to \mathbb{R}$ has $\mu$-integrable logarithm; $D_\mu = \int \log A\,d\mu$ | `A : ℂ → ℝ`, `logA : Integrable (fun w ↦ Real.log (p.A w)) p.μ`, `densityCost μ A := ∫ w, Real.log (A w) ∂μ` | Under `disks`, $A(w) \ge 1 > 0$ holds $\mu$-a.e., so `Real.log (A w)` coincides $\mu$-a.e. with $\ln(A(w)) \ge 0$, and `densityCost μ A` cannot silently fall back to $0$ because `logA` is assumed. |
| For $\mu$-a.e. $w$, $A(w) \ge 1$ and at that same $w$, $\forall r > 0$, $\mu(B(w, r)) \le \min(1, A(w)r)$ (open balls; no uniform upper bound on $A$) | `disks : ∀ᵐ w ∂p.μ, 1 ≤ p.A w ∧ ∀ r : ℝ, 0 < r → p.μ.real (ball w r) ≤ min 1 (p.A w * r)` | `Metric.ball w r` is the open ball $\{z \in \mathbb{C} : |z - w| < r\}$. `∀ r > 0` sits inside `∀ᵐ w ∂p.μ` ("at that same $w$"). No upper bound on $A$ is required. |
| Integer $q \ge 1$ and injective list $y_0, \dots, y_{q-1}$, including support points | `(q : ℕ)`, `positive : 1 ≤ p.q`, `(y : Fin q → ℂ)`, `distinct : Function.Injective p.y` | Exact representation of integers $q \ge 1$ and $q$-tuples of pairwise distinct points in $\mathbb{C}$ with no support exclusion. |
| Ordered off-diagonal sum and main inequality | `offDiag q y := ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i, Real.log ‖y i - y j‖` and `Statement` | Sums over all ordered pairs $(i, j) \in \{0, \dots, q-1\}^2$ with $j \ne i$, omitting the discrete diagonal, bounded above by $2q \sum_i V(y_i) - q^2 I + 12q(1 + \log(2q) + D_\mu)$ in $\mathbb{R}$. |

---

## 3. Targeted Adversarial Audit

### 3.1 Casts, Precedence, and Truncated Subtraction / Division
- **`Frozen.Statement`**: Inspected in `TYPES.txt`:
  `2 * ↑q * ∑ i, Frozen.potential μ (y i) - ↑q ^ 2 * Frozen.energy μ + 12 * ↑q * (1 + Real.log (2 * ↑q) + Frozen.densityCost μ A)`
  Every `q` is coerced to `ℝ` (`↑q`) *before* multiplication, exponentiation, logarithm, or subtraction. Subtraction `-` is on `ℝ` (never truncated `ℕ` subtraction). Since $q \ge 1$, $2q \ge 2 > 0$, so `Real.log (2 * ↑q)` is evaluated strictly in $(0, \infty)$.
- **`Measure.real` (`p.μ.real (ball w r)`)**: In Mathlib, `μ.real s := (μ s).toReal`, which maps `⊤ : ℝ≥0∞` to `0 : ℝ`. A `⊤ ↦ 0` collapse would make `p.μ.real (ball w r) ≤ min 1 (p.A w * r)` vacuous on infinite-measure balls. This is completely prevented by `prob : IsProbabilityMeasure p.μ`, which guarantees `p.μ (ball w r) ≤ p.μ Set.univ = 1 < ⊤` for every ball.
- **`Frozen.scale` and `Frozen.Consumer`**: Inspected in `TYPES.txt`:
  - `scale d H S := 1 + Real.log ↑d + (H + S) / ↑d` uses real division `/ ↑d`, with $d \ge 8(m + 1) \ge 16 > 0$ (since $m \ge 1$ via `Hyp.positive`).
  - `Consumer` uses real divisions `J / ↑d`, `H / ↑d + J / ↑d ^ 2`, `(2 * (↑m / ↑d) - (↑m / ↑d) ^ 2) * J`, and `- ↑m ^ 2 * H / ↑d` (parsed left-to-right at equal precedence for `*` and `/`, i.e. `((↑m ^ 2) * H) / ↑d`). There is no truncated `ℕ` division `m / d`.

### 3.2 `Real.log` Conventions at Zero and Negative Arguments
Mathlib defines `Real.log 0 = 0` and `Real.log (-x) = Real.log x`. Every occurrence is protected against unintended junk values:
1. **`offDiag q y`**: `Hyp.distinct` guarantees $y_i \ne y_j$ for all $j \in \text{Finset.univ.erase } i$, so `‖y i - y j‖ > 0` for every summand.
2. **`potential μ w` and `finiteLog`**: `‖w - t‖ = 0` iff $t = w$. By `Hyp.diffuse`, $\mu(\{w\}) = 0$, so the value at $t = w$ lies on a $\mu$-null singleton and affects neither `Integrable` nor `∫`, matching `CLAIM.md`'s remark on atomlessness.
3. **`densityCost μ A` and `logA`**: One might try to exploit `Real.log (-x) = Real.log x` by setting $A(w) = \pm 2$ on a non-measurable set so `Real.log (A w) = log 2` is integrable while $A$ is not measurable or negative. `Hyp.disks` blocks this by requiring `∀ᵐ w ∂p.μ, 1 ≤ p.A w`: $\{w : A(w) < 1\}$ has $\mu$-measure $0$, and on its full-measure complement $A(w) = \exp(\text{Real.log}(A(w))) \ge 1$, so `AEStronglyMeasurable (Real.log ∘ A) μ` forces $A$ itself to be $\mu$-a.e. measurable and positive, matching `CLAIM.md`'s remark on the almost-everywhere lower bound on $A$.

### 3.3 Quantifier Order, Implicit Class Assumptions, and Uniformity of Constants
- **Quantifier order**: `Statement` universally quantifies `∀ (μ : Measure ℂ) (A : ℂ → ℝ) (q : ℕ) (y : Fin q → ℂ)`. Inside `Hyp.disks`, `∀ r : ℝ, 0 < r → ...` is nested inside `∀ᵐ w ∂p.μ`, matching "For $\mu$-almost every $w$, require $A(w) \ge 1$ and, at that same $w$, for every $r > 0$...". `Hyp.finiteLog` quantifies `∀ w : ℂ` (all complex points, not merely $\mu$-a.e.).
- **Implicit class assumptions**: `Frozen.Input`, `Frozen.Hyp`, `Frozen.Statement`, and `Frozen.Consumer` take zero typeclass arguments (`number of parameters: 0` on `Input` in `TYPES.txt`). `MeasurableSpace ℂ`, norm, metric, and topology on `ℂ` and `ℝ` are canonically fixed by Mathlib imports and cannot be instantiated pathologically.
- **Uniformity of constants**: All constants in `Statement` ($2$, $1$, $12$, $2$) and `Consumer` ($8$, $100$, $2$, $2000$) are fixed numerals independent of $\mu, A, q, y, m, d, H, S, J$.

### 3.4 Non-Vacuity and Downstream Consumer Linkage
- **Non-vacuity**: `Frozen.satisfier` kernel-proves `NontrivialCase good ∧ Hyp good` (with $q = 2$ and $\text{offDiag} > 0$), establishing that `Hyp` is non-vacuous. Section 4 below further confirms `Hyp` admits measures with nonzero energy $I \ne 0$ and genuinely unbounded $A(w)$.
- **Downstream Consumer**: `Frozen.Consumer` matches every hypothesis and the exact target bound of `CLAIM.md` ("Downstream use"): for $q = m$ distinct roots $\rho$, $d \ge 8(m+1)$ (typed `d : ℕ`, matching the polynomial degree parameter in the section 4 cofactor/pencil setting), $H, S \ge 0$, $T = 1 + \log d + (H + S)/d$, $D_\mu \le 100 T$, $\sum_i V(\rho_i) = J/d$, $I = H/d + J/d^2$, and $D_g = \text{offDiag } m\ \rho$, `Frozen.adapter : Frozen.Statement → Frozen.Consumer` is proved without axioms beyond standard Lean/Mathlib foundations and derives
  $$D_g \le \bigl(2(m/d) - (m/d)^2\bigr)J - m^2 H / d + 2000 m T$$
  via algebraic cancellation of the $J$ and $H$ terms and $12m(1 + \log(2m) + D_\mu) \le 12m(T + 100T) = 1212 m T \le 2000 m T$.

---

## 4. Instance Testing (Given Cases and Custom Instance)

All analytical calculations below were independently checked by numerical quadrature in `verify_c1.py` (output recorded in `verify_c1_output.txt`).

### 4.1 Given Satisfier (`Frozen.good` / `Frozen.satisfier`)
- **Input**: $\mu = \text{circleLaw}$ (normalized arc-length $\frac{1}{2\pi}\,d\theta$ on $\{|z| = 1\}$), $A(w) \equiv 1$, $q = 2$, $y = (0, 2)$.
- **Hypotheses & Nontriviality**: `circleLaw` is a compactly supported ($K = S^1$), atomless Borel probability measure with $V(w) = \max(0, \log|w|)$ (`circle_value`), $I = 0$ (`circle_energy`), $\mu(B(w, r)) \le \min(1, r)$ (`circle_ball`), $D_\mu = 0$, $q = 2 \ge 1$, $y_0 = 0 \ne 2 = y_1$, and $\log|y_0 - y_1| = \log 2 > 0$ (`NontrivialCase good`).
- **Evaluation**:
  - $\text{LHS} = \text{offDiag}(2, y) = 2 \log 2 \approx 1.3862943611$.
  - $V(0) = 0$, $V(2) = \log 2$, $I = 0$, $D_\mu = 0$.
  - $\text{RHS} = 4 \log 2 - 0 + 24(1 + \log 4 + 0) = 24 + 52 \log 2 \approx 60.0436533891$.
  - **Result**: $\text{LHS} \le \text{RHS}$ holds with slack $24 + 50\log 2 \approx 58.6573590280$.

### 4.2 Given Excluded Case (`Frozen.bad` / `Frozen.excluded`)
- **Input**: $\mu = \text{circleLaw}$, $A(w) \equiv 1$, $q = 2$, $y = (0, 0)$.
- **Exclusion Check**: Fails `CLAIM.md`'s injectivity requirement ($y_0 = y_1 = 0$) and is rejected in Lean by `Frozen.excluded : ¬ Hyp bad` via `Hyp.distinct`.
- **Junk-Value Diagnostic**: Without `Hyp.distinct`, Lean's `Real.log 0 = 0` would evaluate `offDiag 2 bad.y` to $0$ (instead of the mathematical $-\infty$) against $\text{RHS} = 24 + 48\log 2 \approx 57.2710646669$. `Hyp.distinct` properly bars non-injective tuples from the domain of `Statement`.

### 4.3 Given Boundary Case (`Frozen.single` / `Frozen.Endpoint` / `Frozen.boundary`)
- **Input**: $\mu = \text{circleLaw}$, $A(w) \equiv 1$, $q = 1$, $y = (1)$.
- **Boundary Features Tested**: Simultaneously tests the lower endpoint $q = 1$ (empty off-diagonal sum) and a point lying directly on the support ($y_0 = 1 \in S^1 = \operatorname{supp}(\mu)$).
- **Evaluation**:
  - $\text{LHS} = \text{offDiag}(1, y) = 0$.
  - $V(1) = 0$, $I = 0$, $D_\mu = 0$.
  - $\text{RHS} = 2(1)(0) - 1^2(0) + 12(1)(1 + \log 2 + 0) = 12(1 + \log 2) \approx 20.3177661667$.
  - **Result**: `Endpoint` holds (`0 = 0` and `0 ≤ 12(1 + log 2)`).

### 4.4 Custom Instance (Unbounded Density $A$, Nonzero Energy $I$, Support Singularity, and `Consumer`)
Because all three given cases use `circleLaw` where $I = 0$ and $A \equiv 1$ ($D_\mu = 0$), we test the radially symmetric probability measure on the closed disk $\overline{B}(0, R)$ ($R > 0$) defined in polar coordinates on $(0, R] \times (0, 2\pi]$ by
$$d\mu_R(\rho e^{i\theta}) = \frac{1}{2\sqrt{R\rho}}\,d\rho\,\frac{d\theta}{2\pi}, \qquad A_R(w) = \begin{cases} 0 & w = 0, \\ \max\!\bigl(1, \sqrt{2/(R|w|)}\bigr) & 0 < |w| \le R, \\ 1 & |w| > R. \end{cases}$$

- **Verification of `CLAIM.md` / `Hyp` hypotheses**:
  1. *Probability, atomless, compact support*: $\int_0^R \frac{d\rho}{2\sqrt{R\rho}} = 1$, $\mu_R(\{z\}) = 0$ for every $z \in \mathbb{C}$ (including $z = 0$), and $\operatorname{supp}(\mu_R) = \overline{B}(0, R)$ is compact.
  2. *Integrability and continuous potential*: Averaging Jensen's circle formula $\int \log|w - t|\,d\mu_\rho(t) = \max(\log|w|, \log\rho)$ against $\frac{d\rho}{2\sqrt{R\rho}}$ yields the globally continuous potential
     $$V_R(w) = \begin{cases} \log R - 2 + 2\sqrt{|w|/R} & |w| \le R, \\ \log|w| & |w| > R, \end{cases}$$
     and exact nonzero energy $I_R = \int V_R\,d\mu_R = \log R - 1$.
  3. *Unbounded density and essentiality of `∀ᵐ w ∂μ`*: For $s = |w| > 0$ and any $r > 0$, $B(w, r)$ only meets circles $\{|z| = \rho\}$ with $\rho \in (\max(0, s - r), s + r)$, giving
     $$\mu_R(B(w, r)) \le \frac{\sqrt{s + r} - \sqrt{\max(0, s - r)}}{\sqrt{R}} \le \sqrt{\frac{2}{R s}}\,r \le A_R(w) r$$
     (since $\sqrt{s+r} + \sqrt{s-r} \ge \sqrt{2s}$ for $0 < r \le s$, and $2r^2 - sr - s^2 = (2r+s)(r-s) > 0$ for $r > s$). Thus $\mu_R(B(w, r)) \le \min(1, A_R(w) r)$ and $A_R(w) \ge 1$ hold on $\mathbb{C} \setminus \{0\}$ (full $\mu_R$-measure), while $A_R(w) \to +\infty$ as $w \to 0$. At the $\mu_R$-null origin $w = 0$, $\mu_R(B(0, r)) = \sqrt{r/R}$ violates every linear bound $C r$ as $r \to 0^+$, demonstrating that the $\mu$-a.e. quantifier in `Hyp.disks` is genuinely needed.
- **Test at $R = 1$, $q = 4$, $y = (0, 1/4, -1, 2i)$** (combining the singular support point $0$, interior point $1/4$, boundary point $-1$, and exterior point $2i$):
  - $I_1 = -1$, $D_{\mu_1} = 1 + \frac{1}{2}\log 2 \approx 1.3465735903$.
  - $V_1(0) = -2$, $V_1(1/4) = -1$, $V_1(-1) = 0$, $V_1(2i) = \log 2$.
  - $\text{LHS} = \text{offDiag}(4, y) \approx 2.0712292016$.
  - $\text{RHS} = 8(-3 + \log 2) - 16(-1) + 48(1 + \log 8 + 1 + \frac{1}{2}\log 2) \approx 209.9939037786$ (slack $\approx 207.9226745770 \ge 0$).
  - Multi-scale $q = 8$ root-of-unity clusters $\{ \varepsilon e^{2\pi i k / 8} \}_{k=0}^7$ across $\varepsilon \in [10^{-6}, 10]$ also satisfy $\text{LHS} \le \text{RHS}$ (minimum slack $\approx 492.703123$).
- **Downstream `Consumer` test at $R = 4$, $m = 4$, $d = 40 = 8(m+1)$**:
  - With $\rho = (0, 1/4, -1, 2i)$, $I_4 = \log 4 - 1 \approx 0.3862943611$, $D_{\mu_4} = \frac{\sqrt{2}}{4} \approx 0.3535533906$, $J = d \sum_i V_4(\rho_i) \approx 18.3756402741$, $H = d I_4 - J/d \approx 14.9923834379 \ge 0$, and $S = 0.5 \ge 0$, all `Consumer` hypotheses hold ($D_{\mu_4} \le 100 T \approx 507.6189040063$) and
    $$D_g \approx 2.0712292016 \le \text{Statement RHS} \approx 162.2781750260 \le \text{Consumer RHS} \approx 40607.0067387770.$$
