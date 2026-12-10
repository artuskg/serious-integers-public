# Wave 8 (`W8-03`) — Wall 3: Ordinary-Prime Height-1 Valuation Blindness on `11a1` & Exact Derivation of November's `m ≤ 2√x` Scale Barrier

You have the attached December 8, 2026 Lean archive (`statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Background and Exact Wave 7 Results Established to Date

A direct source-code anatomy of November's `grh-lean` (`lsernau/grh-lean`, commit `72fead10`) paired with Wave 7 (`W7-02`, `W7-05`) exposed two decisive structural boundaries on Wall 3:

1. **Formal-group height blindness at ordinary primes (`11a1`):**
   In November's `grh-lean`, the local prime divisibility `gain_p` comes from $\gamma_p = 1/(p-1) - \rho_p$, where $\rho_p = v(\pi_p)/(q_p - 1)$ equals $1/(p-1)$ for split primes (height 1), $1/(p^2-1)$ for inert primes (height 2), and $1/(2p-2)$ for ramified primes. Thus **`gain_p = 0` at every split/ordinary prime** (`gain_eq_zero`), and the local functional sees the reduction at $p$ **only through the height of the formal group**!
   On the non-CM elliptic curve $E = \mathrm{11a1}: y^2 + y = x^3 - x^2 - 10x - 20$ ($j = -122023936/161051$, $S_{11a1}(10^6) = \sum_{p \le 10^6} a_p \log p = -93415.74296984\ldots$ from `W7-05`), ordinary primes have **density 1**, while supersingular primes ($p = 19, 29, 199, \ldots$) have $a_p = 0$ (for $p \ge 5$). Consequently, any engine attacking $\sum_{p \le X} a_p \log p \ge -C_\varepsilon X^{1+\varepsilon}$ (and hence RH for $L(E, s)$ via `IsPolar.landau`, which transfers cleanly because $L(E, s)$ is entire!) MUST extract a local invariant that depends on **$a_p$ at ordinary primes**!
2. **The undetermined `m ≤ 2√x` scale barrier in November's `grh-lean`:**
   In November's `MainInequality`, the saving in `Data.primeRemainder_le` is $\log^6 b / m$, where $m$ is the number of theta lifts in one chain, and $m$ is constrained to $m \in [\sqrt{x}, 2\sqrt{x}]$. Fable's `72fead10` anatomy flagged as explicitly undetermined: **what exact mathematical constraint pins $m \le 2\sqrt{x}$?** Understanding this is critical because pushing $m \gg x^{1/2 + \eta}$ in any valid size-vs-divisibility engine would yield a zero-free strip $\Re s > \frac{1}{2} - \eta$, contradicting the unconditional existence of nontrivial zeros on $\Re s = 1/2$!

---

## Pure-Mathematical & Computational Targets

### Target 1 — Height-1 Formal-Group Valuation Blindness Theorem & Ordinary-Prime Invariants on `11a1`
Work concretely on $E = \mathrm{11a1}: y^2 + y = x^3 - x^2 - 10x - 20$ over $\mathbb{Z}$ (good reduction away from $11$) and compute exact formal-group data for all good primes $p \le 100$ (plus supersingular census for $p \le 1000$):
1. **Prove the Height-1 Formal-Group Valuation Blindness Theorem:**
   Let $p$ be an odd prime of ordinary good reduction for an elliptic curve $E/\mathbb{Z}_p$ ($p \nmid a_p$), with invariant differential $\omega = \sum_{n=1}^\infty c_n T^{n-1} dT$ ($c_1 = 1$, $c_n \in \mathbb{Z}_p$) and formal logarithm $z = \log_{\widehat{E}}(T) = \sum_{n=1}^\infty \frac{c_n}{n} T^n$ (inverse $T = \exp_{\widehat{E}}(z) = \sum_{n=1}^\infty \frac{e_n}{n!} z^n$).
   - Using Honda's theorem / Lubin–Tate isomorphism over $\mathbb{Z}_p^{\mathrm{ur}}$ (specifically $c_{np} - a_p c_n + p c_{n/p} = 0$ for all $n \ge 1$, with $c_{n/p} = 0$ if $p \nmid n$), prove **rigorously** that for EVERY ordinary prime $p \nmid a_p$:
     (a) $v_p(c_{p^k}) = 0$ for all $k \ge 0$, and more generally $c_{p^k} \equiv a_p^k \pmod p$;
     (b) the $p$-adic valuation $v_p(e_n)$ of every coefficient of $\exp_{\widehat{E}}(z)$ — and hence the sharp lower bound on $v_p(\partial_z^j f(0))$ for arbitrary $f \in \mathbb{Z}_p[[T]]$ — satisfies the **exact same $p$-adic valuation profile** as the multiplicative formal group $\widehat{\mathbb{G}}_m$ ($\exp(z) - 1$, where $e_n = 1$, $v_p(e_n) = 0$, $\rho_p = 1/(p-1)$, $\gamma_p = 0$!), **completely independent of the value or sign of $a_p \in (\mathbb{Z}/p\mathbb{Z})^\times$**!
   - Verify this computationally on `11a1` by computing the exact formal logarithm and exponential coefficients $(c_n, e_n)$ up to $n = 30$ (and $c_{p^k} \bmod p^3$ for $k = 1, 2, 3$) at ordinary primes of **opposite $a_p$ sign** ($p = 3$ with $a_3 = -1$, $p = 5$ with $a_5 = 1$, $p = 7$ with $a_7 = -2$, $p = 13$ with $a_{13} = 4$, $p = 17$ with $a_{17} = -2$) AND at the first supersingular prime $p = 19$ ($a_{19} = 0$), showing explicitly:
     - $v_p(e_n) = 0$ (no extra divisibility!) at all ordinary primes regardless of whether $a_p > 0$ or $a_p < 0$,
     - whereas at supersingular $p = 19$, extra $19$-adic divisibility appears starting at $n = 19$ ($v_{19}(c_{19}) \ge 1$, $v_{19}(e_{19}) \ge 1$)!
2. **Test concrete ordinary-prime local functionals that DO depend on $a_p$:**
   Explicitly compute and compare three canonical ordinary-prime invariants on `11a1` for $p \in \{3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47\}$:
   - **(a) Atkin–Swinnerton-Dyer / unit-root congruence:** The unique unit root $\alpha_p \in \mathbb{Z}_p^\times$ of $X^2 - a_p X + p = 0$ satisfies $v_p(c_{np} - \alpha_p c_n) \ge v_p(n) + 1$, whereas $v_p(c_{np} - \beta c_n) = 0$ for any $\beta \not\equiv a_p \pmod p$.
   - **(b) $p$-adic Mazur–Tate–Bernardi $\sigma$-function $\sigma_p(T) \in \mathbb{Z}_p[[T]]$:** Compute the exact canonical parameter $c_2(E, p) \in \mathbb{Z}_p$ (modulo $p^3$) from the canonical lifting / Eisenstein series $E_2$ relation $c_2 \equiv \frac{1}{12}(a_1^2 + 4a_2 - E_2(E,\omega))$ and determine whether $v_p(\sigma_p^{(n)}(0))$ sees $a_p$ or only sees whether $p$ is anomalous ($a_p \equiv 1 \pmod p$)!
   - **(c) Global coupling obstruction for size-vs-divisibility:** Prove explicitly **why** a multiplicative $p$-adic norm / divisibility bound on a single global algebraic object over $\mathbb{Z}$ (of the form $\prod_p |F|_p \cdot |F|_\infty \ge 1$) cannot extract a signed sum $\sum a_p \log p$ from the mod-$p$ unit root $\alpha_p \equiv a_p \pmod p$ **unless** the global object carries a **linear operator whose trace or determinant encodes $a_p$ as an archimedean/algebraic multiplicity** (e.g., Frobenius/Hecke action on a lattice of rank growing with $a_p$ or explicit $p$-torsion / $T_p$ eigenvalue)! Make this sharp and falsifiable (either construct a concrete counterexample showing raw $v_p$-divisibility fails, OR show the exact minimal operator-rank/determinant mechanism that DOES couple $a_p$ across primes!).

### Target 2 — Exact Mathematical Derivation of November's `m ≤ 2√x` Scale Barrier
Analyze the coupled size-vs-divisibility inequalities from November's `MainInequality` (exact parameters as read from `72fead10`):
- $a = x b$ (weight ratio $x$), prime cutoff $x_1$, chain length $m$, rank $k$ (source), target dimension $d_T$, error unit $L_0 = f a \log^4 b$,
- Main cancellation: $d_T(M - 3 L_0) \le n(M - m R + L_0) + 2\delta$, where $M = m k \cdot \mathrm{directionAmount}$, $n \ge (1 - 4/b^2) d_T$, carrying index $2\delta \le 20 d_T \log(1 + 2b^2) \cdot f a \log^3 b$, and `denominatorBudget` $= f a \log^3 b / (m k)$, while `defectBound l` $\propto (m/k)(\cdots)$,
- Saving: $R \le \frac{f a \log^5 b}{m \cdot (\text{scale})} \leadsto \frac{\log^6 b}{m}$.
1. **Derive the exact parameter-coupling barrier forcing $m \le O(\sqrt{x})$:**
   Formulate the exact system of asymptotic inequalities connecting $(a, b, x, m, k, d_T)$ (including: (i) the $n$ vs $d_T$ rank-leakage term $(d_T - n) M \le \frac{4}{b^2} d_T \cdot m k \cdot \Theta(a \log x)$ needing to stay $\le O(d_T f a \log^5 b)$ — **LOOK AT THAT TERM:** $\frac{4}{b^2} m k \cdot b \log x \sim \frac{m k}{b} \log x$ vs $a \log^5 b = x b \log^5 b$, AND the `defectBound` vs `denominatorBudget` inequality $(m/k) \cdot b \lesssim f a \log^3 b / (m k) \implies m^2 b \lesssim f x b \log^3 b \implies \mathbf{m^2 \lesssim f x \log^3 b}$, i.e., **$\mathbf{m \lesssim \sqrt{x}}$**!!).
   WAIT — check EVERY term in the system carefully! Verify whether $(m/k)\cdot b \lesssim f a / (m k)$ (the `defectBound` $\le$ `denominatorBudget` balance!) AND/OR the Hadamard/volume-height balance literally yields $m^2 \le C x$ (explaining `m ∈ [√x, 2√x]` down to the exact exponent $1/2$!!).
2. **Prove the Unconditional Analytic Wall Against $m \gg x^{1/2+\eta}$:**
   Using the exact partial-summation formula $R_q(x) = -\int_x^\infty \Delta(t) t^{-2}\,dt$ (from `72fead10` §7.2) and Landau's theorem / explicit formula for a Dirichlet $L$-function (or $\zeta(s)$ / $L(E_{11a1}, s)$) having a known nontrivial zero $\rho_0 = \frac{1}{2} + i \gamma_0$ on the critical line:
   - Prove rigorously that a one-sided bound $R(x) \le C x^{-(1/2 + \eta)}$ for any $\eta > 0$ is **unconditionally false** whenever the meromorphic quotient has a pole (zero of $L$) at $\rho_0$ with $\Re(\rho_0) = 1/2$ (via `IsPolar.landau` or Mellin inversion of $\int_1^\infty (R(x) - C x^{-1/2-\eta}) x^{s-1}\,dx$ at $s = 1/2 + i\gamma_0$!).
   - Thus connect the algebraic parameter ceiling $m \le O(\sqrt{x})$ directly to the analytic $\Re s = 1/2$ barrier!

---

## Mandatory Lean `4.34.1` Formalization Requirements (Gate-A v3)

Deliver **one complete, self-contained Lean `4.34.1` (`Mathlib v4.34.1`, commit `d13f23b7`) module** named `Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean` in a **single closed** ```` ```lean ```` code block inside your Markdown reply.

**Strict Gate-A v3 Compliance Rules:**
- **Imports:** `import Mathlib` and `import ExtendedRiemannHypothesis` (the unmodified archive file from the attached TAR).
- **Zero cheats:** NO `sorry`, NO `admit`, NO custom `axiom`, NO `unsafe`, NO `set_option maxHeartbeats 0` (use at most `set_option maxHeartbeats 1600000`), NO proxy replacements for `ExtendedRiemannHypothesis`.
- **Mandatory concrete theorems to formalize and prove in Lean:**
  1. **Height-1 Honda Recurrence & Valuation Blindness Theorem:**
     For any prime $p$ (`[Fact p.Prime]`) and any integer $a \in \mathbb{Z}$ with `¬ (p : ℤ) ∣ a` (ordinary condition), define the Honda recurrence sequence $c_n$ on powers of $p$ (`c 0 = 1`, `c 1 = a`, `c (k + 2) = a * c (k + 1) - p * c k`) and prove:
     - `∀ k, (c k : ZMod p) = (a : ZMod p) ^ k` and `∀ k, ¬ (p : ℤ) ∣ c k` (`padicValInt p (c k) = 0`), proving valuation blindness to the value/sign of $a \not\equiv 0 \pmod p$!
     - **Contrast / negative control (same file):** When `(p : ℤ) ∣ a` (supersingular, e.g. `11a1` at $p = 19, a_{19} = 0$), prove `∀ k ≥ 1, (p : ℤ) ^ ((k + 1) / 2) ∣ c k` (strictly positive $p$-adic divisibility!).
     - **Atkin–Swinnerton-Dyer separation witness (same file):** Prove that for two ordinary traces $a_1 \not\equiv a_2 \pmod p$ (instantiated concretely on `11a1` vs quadratic twist at $p = 5, 7, 13$), the difference $c_2(a_1) - a_2 c_1(a_1) \not\equiv 0 \pmod p$ whereas $c_2(a_1) - a_1 c_1(a_1) = -p \equiv 0 \pmod p$!
  2. **Exact Scale-Barrier Theorem ($m \le C\sqrt{x}$):**
     Formalize the exact coupled inequality system (`defectBound ≤ denominatorBudget` AND `rankLeakage ≤ errorBudget`) and prove cleanly that any feasible tuple $(a, b, x, m, k, \dots)$ with $a = x b$ satisfies $m^2 \le C x$ (with both a concrete feasible witness at $m \asymp \sqrt{x}$ AND an explicit infeasibility counterexample at $m > C\sqrt{x}$!).
  3. **Exact `ExtendedRiemannHypothesis` compatibility & zero-crossing scale corollary** (with explicit positive & negative controls).
  4. End with `#print axioms` on every public theorem.

## Output Discipline
- Tag claims explicitly (`[proved]`, `[computed]`, `[obstruction]`, `[open]`).
- State honestly if no Lean compiler is present in your sandbox; verify every formal-group expansion, $p$-adic valuation, `11a1` prime table, and scale inequality with exact Python arithmetic before emitting the complete inline ```` ```lean ```` file.
- Do NOT create `.zip`/`.tar` archives, do NOT run `elan`/`lake`/`curl`, and include ALL tables, proofs, and the **complete** Lean module inline in your final response.
