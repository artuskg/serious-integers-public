# Stage-B Wave 2B — Sol `xhigh` Campaign 08 (PLAN Local Brief #3): Proving or Breaking the Prime-Moment-to-Abundance Lemma on the Totally Real $A_5$ Quintic

**Premise (fixed):** Assume Levent Alpöge & colleague's attached 41 Lean 4 statement files (`statements_only.tar`) are mathematically sound. Pure-Mathematical Filter Rule applies.

## Launchpad & Exact Benchmarks (Wiki v3 `B22`–`B27` & `12-stage-b-plan-review.md`)
1. **The Exact Unresolved Benchmark Field:**
   - Totally real $A_5$ quintic $f(t) = t^5 - t^4 - 18t^3 - 15t^2 + 13t + 3$, ramified ONLY at $p = 41959$ with $I = D = C_3$ (Euler factor $(1 - 41959^{-s})^{-1}$, conductor $41959^2$; $f \equiv (t+12190)(t+16862)(t+4302)^3 \pmod{41959}$).
   - Target representation: $\rho = \chi_3$ ($d = 3$, values in $\mathbb{Q}(\phi)$, orthogonal root number $+1$, $L(s,\chi_3) = J(s)/R(s)$ with $J^2 = PQR$ and deg-10 minimal denominator $L = \zeta\cdot Q / \zeta_{F_{10}}$).
2. **Closed Formal-Model Benchmarks (Fable Front 3 — Every Candidate Proof MUST Separate All Five!):**
   - Two minimal $A_5$ pole patterns: $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ AND $\Xi = -\chi_3 + \chi_{3'} + \chi_5$ (both have $(p,q,r,j) = (0,0,2,1)$ off center, and $2\Theta, 2\Xi$ have $(0,0,4,2)$ at $s = 1/2$).
   - **Countermodel `I'` ($q=5$):** satisfies Hecke entireness + Galois conjugacy, breaks unitarity at $5$ → pole at $\gamma = 0.6507$.
   - **Countermodel `III` ($C_2^3$):** satisfies Hecke entireness + honest unitary degree-3 factors at every prime, breaks Galois conjugacy & has prime second moment $5$ → exact pole at $\frac{1}{2} + 6.648453i$ with order vector $\Theta$.
   - **Countermodel `IV` ($\mathrm{SL}_2(\mathbb{F}_3), \chi_2$):** satisfies **every axiom including Galois conjugacy** (even though Artin holds for $\mathrm{SL}_2(\mathbb{F}_3)$!), breaks **ONLY prime second moment ($4$ instead of $1$)** → pole at $\frac{1}{2} + 6.648453i$!
   - **`Target-3C` (Second-Moment Seesaw):** Prove $S_{F,w}(X) = o(\sqrt{X})$ (equivalently, exact distinct-divisor off-diagonal cancellation $\sum_{m\neq n} a_F(m)\overline{a_F(n)} w(m/X)w(n/X) = -C_{F,w} X + o(X)$) for $F = N/D$ with unitary degree-$d$ Euler factors, prime first moment $o(X)$, and **prime second moment $(1+o(1))X$**.
3. **CRITICAL OBSTRUCTION TO BEAT (Wiki v3 `12-stage-b-plan-review.md:41`):**
   - In `B07`, November's `isSpread_of_second_moment` takes a finite unitary action, a commuting projection, a near-isometry, and an **OPERATOR Hilbert–Schmidt second-moment bound** for the projected map — NOT merely a scalar prime average $\sum_{p\le X} |a(p)|^2 \log p \sim X$!
   - **The $d^2$ Rank-Ceiling Trap:** In $V \otimes \mathbb{C}^b$ with deck action ONLY on $V$ of dimension $d$, one seed has multiplicity support of dimension $\le d$ by tensor expansion, so its translates span at most **$d^2$ dimensions for arbitrarily large $b$**! Any external multiplicity space that fails to **mix the multiplicity space itself** is dead on arrival!

## Your 4-Part Mission
1. **Construct a Multiplicity-Mixing Integral Cross-Index Evaluation Map:**
   - On the totally real $A_5$ quintic $t^5 - t^4 - 18t^3 - 15t^2 + 13t + 3$ (using Carbon's denominator-free $\mathrm{SL}_3(\mathbb{Z}[\phi])$ lattice $V_0$, inert-prime 2-cycle $V_{\chi_3} \to V_{\chi_{3'}} \to V_{\chi_3}$, and Astra's two signed Gram pencils $bI \mp F_X$), explicitly construct an integral cross-index evaluation map with an external multiplicity space $\mathcal{M}_b$ whose group/Frobenius action **genuinely mixes $\mathcal{M}_b$** (escaping the $d^2 = 9$ rank ceiling!).
   - Specify its commuting projection, carrying index, and exact upper/lower bounds for both signed Gram pencils!
2. **Operator Hilbert–Schmidt Second Moment vs. Analytic Prime Second Moment:**
   - Compute the **projected operator Hilbert–Schmidt second moment**, surviving rank, and carrying index of your construction, and derive the exact dictionary converting $\sum_{p\le X} |a_{\chi_3}(p)|^2 \log p \sim X$ (prime second moment $1$) into the operator second moment required by `isSpread_of_second_moment`!
   - Explicitly test whether your inference **SUCCEEDS** on the true totally real $A_5$ quintic (producing the signed distinct-divisor cancellation $-C_w X + o(X)$ or a $C/M \cdot \sqrt{X}$ contracting bound at fixed precision $M$) while **FAILING** on ALL FIVE benchmarks: `I'`, `III`, `IV`, $\Theta$, and $\Xi$!
3. **Rank-Ceiling / Mixing-Obstruction Dichotomy Theorem:**
   - If your explicit mixing constructions hit a new rank ceiling, carrying-index blowup, or fail to distinguish Model `IV` (prime second moment $4$) from the true $A_5$ field (prime second moment $1$) at the operator level, **prove a sharp general Rank-Ceiling / Mixing Obstruction Theorem** characterizing the exact class of multiplicity-mixing maps ruled out and the precise cross-index correlation axiom needed to break through!
4. **Runnable Verification Script:**
   - Deliver `verify_w2b_08_prime_moment_abundance.py` executing exact finite-window checks on $t^5 - t^4 - 18t^3 - 15t^2 + 13t + 3$, verifying escape from the $d^2 = 9$ rank ceiling, and running the identical operator-moment test on Models `I'`, `III`, `IV`, $\Theta$, and $\Xi$!
