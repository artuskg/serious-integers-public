# Wave 7 Batch 2 — `W7-05` (6 Pro): Wall 3 Exact $A_5$ `5A`-vs-`5B` Series $D(s)$, Function-Field $A_5$-Cover Finite Control & `11a1` Aggregate Landau Sum

You have the attached `statements_only.tar` containing the 41-file December 2026 Lean 4 arithmetic framework (including `ArtinHolomorphy.lean`, `DedekindConjecture.lean`, `ExtendedRiemannHypothesis.lean`).

## Background & Sharp Reductions From Our Four-Model Re-Read

Recent cross-family audits drastically sharpened both fronts of Wall 3 (`ArtinHolomorphy` and `E/ℚ` RH):
1. **Conductor-$40{,}000$ vs. Totally Real $41959^2$:** The quintic $T^5 + 20T + 16$ (discriminant $40000^2$? / conductor $40{,}000$) has signature $(1, 2)$ — an **odd** icosahedral lift — so Khare–Wintenberger + Gelbart–Jacquet already make both 3D $A_5$ characters unconditionally automorphic and entire! The genuinely open Wall 3 test case is the **totally real $A_5$ quintic**
   $$f(t) = t^5 - t^4 - 18t^3 - 15t^2 + 13t + 3 \qquad (\operatorname{disc}(f) = 41959^2,\;\; 5\text{ real roots},\;\; \mathrm{Gal}(f) \cong A_5).$$
2. **Exact Reduction of All $A_5$ Artin Holomorphy to ONE Inequality & ONE `5A`-vs-`5B` Series:**
   - The 5D irrep $\chi_5 = \operatorname{Ind}_{A_4}^{A_5} \psi_3$ is monomial $\implies L(s, \chi_5)$ is unconditionally entire ($n_5(s_0) \ge 0$).
   - The product $L(s, \chi_3)\,L(s, \chi_3') = \zeta_{F_{12}}(s) / \zeta_{F_6}(s) = L(s, \varepsilon_{F_{12}/F_6})$ is an abelian quadratic Hecke $L$-function $\implies$ unconditionally entire ($m(s_0) := n_3(s_0) + n_3'(s_0) \ge 0$).
   - Therefore ALL of $A_5$ Artin holomorphy reduces to: (a) Dedekind's quotient $\zeta_{F_5}/\zeta$ ($n_4 \ge 0$), PLUS (b) **one single inequality**:
     $$|n_3(s_0) - n_3'(s_0)| \;\le\; \operatorname{ord}_{s_0} L(s, \varepsilon_{F_{12}/F_6}).$$
   - Crucially, EVERY linear functional built from subfield Dedekind zeta functions or $\mathbb{Q}$-valued class functions of $A_5$ takes identical values on conjugacy classes `5A` and `5B` (hence vanishes on $\chi_3 - \chi_3'$ and cannot distinguish $\Theta$ from $\chi_4$)! The difference $n_3 - n_3'$ lives **exclusively** in the signed `5A`-vs-`5B` Frobenius series
     $$D(s) \;=\; \sum_{p, k \ge 1} \bigl(\mathbf{1}_{5A}(\operatorname{Frob}_p^k) - \mathbf{1}_{5B}(\operatorname{Frob}_p^k)\bigr)\,\frac{\log p}{p^{ks}}.$$
3. **Exact Success Criterion for $E/\mathbb{Q}$ (`11a1`) RH via Landau's Lemma:**
   Assuming Wiles–BCDT modularity of $E/\mathbb{Q}$, Landau's lemma applied to the nonnegative Dirichlet series $-\frac{L'}{L}(E, s) + \cdots$ (or the one-sided explicit formula) reduces RH for $L(E, s)$ to **ONE explicit one-sided aggregate inequality**:
   $$\sum_{p \le X} a_p(E)\,\log p \;\ge\; -C_\varepsilon\, X^{1 + \varepsilon} \quad\Longleftrightarrow\quad S_E(X) := \sum_{p \le X} \log p \sum_{x \bmod p} \left(\frac{f_E(x)}{p}\right) \;\le\; C_\varepsilon\, X^{1 + \varepsilon}$$
   (since $a_p(E) = -\sum_{x \bmod p} \left(\frac{f_E(x)}{p}\right)$ for odd good primes). Notice the sign: this is an **upper bound on summed point counts** — the exact direction Stepanov delivers — whereas Hasse's bound prime-by-prime only gives $O(X^{3/2})$!

---

## Your Mission (Pure-Mathematical Filter: Exact Computations, Finite Controls & Proofs Only)

### Part 1 — Function-Field $A_5$-Cover Finite Control (Testing Non-Weil Sign Mechanisms)
Over $\mathbb{F}_q(t)$, Stepanov–Bombieri puts Artin zeros *and* poles on $|T| = q^{-1/2}$, whereas polynomiality ($n_\alpha(\chi_3) \ge 0$, i.e., no poles) is Weil's trace formula on the genuine $G$-module $H^1(Y_{\bar{\mathbb{F}}_q}, \mathbb{Q}_\ell)$.
1. **Construct an Explicit Galois $A_5$-Cover $Y \to \mathbb{P}^1_{\mathbb{F}_q}$:**
   - Choose a concrete small prime power $q$ with $5 \nmid q$ (e.g., $q = 7, 11, 13, 19$, or $q = 29, 31$ where $\sqrt{5} \in \mathbb{F}_q$ or using a concrete explicit quintic cover $F(t, u) = 0$ over $\mathbb{F}_q(t)$ with Galois group $A_5$ — e.g., specialization of the rational $A_5$-extension or Abhyankar/Mestre/Serre explicit $A_5$-polynomial over $\mathbb{F}_q(t)$ with explicit ramification divisor!).
   - Verify via Chevalley–Weil that $\chi_3$ (and $\chi_3'$) occur with **strictly positive multiplicity** in $H^1(Y_{\bar{\mathbb{F}}_q}, \mathbb{Q}_\ell)$ (compute the exact genera $g(Y)$, $g(Y/A_4)$, $g(Y/D_5)$, $g(Y/C_5)$, and exact degrees $\deg L(T, \chi_3) = \deg L(T, \chi_3')$).
   - Compute the **exact Frobenius conjugacy class counts** $(c_{1}, c_{2}, c_{3}, c_{5A}, c_{5B})$ at unramified places of $\mathbb{P}^1_{\mathbb{F}_{q^r}}$ for $r = 1, 2, \dots, d$ (enough to determine $L(T, \chi_3)$ and $L(T, \chi_3')$ completely via Newton identities + functional equation!), verifying explicitly that $L(T, \chi_3)$ and $L(T, \chi_3')$ are **polynomials** with all reciprocal roots of modulus $\sqrt{q}$!
2. **Construct an Explicit Integrality-Checked Altered Counterfeit Table:**
   - Perturb the genuine $A_5$-cover's spectral table by shifting one reciprocal-root pair $\alpha, \bar{\alpha}$ on $|z| = \sqrt{q}$ (or a pair at the same root of unity / real point $\pm \sqrt{q}$) via $n_\alpha(\chi_3) \mapsto n_\alpha(\chi_3) - 1$ and $n_\alpha(\chi_3') \mapsto n_\alpha(\chi_3') + 1$ (keeping $n_3 + n_3'$, all subfield zeta functions, and all rational class-function traces **100% unchanged**!).
   - **Check exact integrality:** Do the resulting altered Frobenius class counts $N_r(5A), N_r(5B)$ remain integers (and nonnegative) for all $r \ge 1$? Note that changing $L(T, \chi_3)$ by $(1-\alpha T)^{-1}$ and $L(T, \chi_3')$ by $(1-\alpha T)$ shifts the trace of $\chi_3 - \chi_3'$ by $\pm \alpha^r$ (and hence $\Delta(N_r(5A) - N_r(5B))$ by a multiple of $\alpha^r / \sqrt{5}$)! Derive the **exact algebraic condition on $\alpha$ (and quadratic conjugate $\alpha'$) for all altered conjugacy-class counts $N_r(C)$ to remain integers in $\mathbb{Z}_{\ge 0}$** for all $r \ge 1$!
   - **Decisive Mechanism Test:** Run candidate non-Weil Stepanov-type / Gram-positivity / auxiliary-polynomial mechanisms on BOTH the genuine cover and the altered table. Prove precisely what separates them (or prove that any mechanism depending only on subfield zetas / rational class functions is blind to $\chi_3 - \chi_3'$, and pinpoint the exact input needed to certify $n_\alpha(\chi_3) \ge 0$)!
3. **Totally Real Conductor-$41959^2$ $A_5$ Field Numerical Probe:**
   - For $f(t) = t^5 - t^4 - 18t^3 - 15t^2 + 13t + 3$, compute the Frobenius classes `1, 2, 3, 5A, 5B` (distinguishing `5A` from `5B` explicitly via the resolvent / Galois action on $\sqrt{5}$ or $F_{12}$ / explicit splitting in the 12-element $A_5/C_5$ coset representation!) for primes $p \le 5000$, and tabulate the partial sums of $D(s)$ ($\sum_{p \le X} (\mathbf{1}_{5A} - \mathbf{1}_{5B})(\operatorname{Frob}_p) \log p$) to see its empirical oscillation scale $O(\sqrt{X})$.

### Part 2 — Exact Aggregate Landau Sum $S_{11a1}(X)$ & One-Object-Over-$\mathbb{Z}$ Stepanov Barrier
For the non-CM elliptic curve **`11a1`**: $y^2 + y = x^3 - x^2 - 10x - 20$, equivalently $(2y+1)^2 = f(x) := 4x^3 - 4x^2 - 40x - 79$:
1. **Tabulate $S_{11a1}(X) = \sum_{p \le X,\; p \neq 2, 11} \log p \sum_{x \bmod p} \left(\frac{f(x)}{p}\right) = -\sum_{p \le X,\; p \neq 2, 11} a_p(11a1)\log p$** up to $X = 10^6$ (or as high as fast exact computation in Python permits — e.g. via the eta-product $q \prod_{n \ge 1}(1-q^n)^2(1-q^{11n})^2 = \sum a_n q^n$, which computes ALL $a_p$ up to $X = 10^6$ in $< 2$ seconds using pentagonal numbers!!). Compare $S_{11a1}(X)$ against $\pm \sqrt{X}\log X$, $X$, and $X^{3/2}$ at logarithmic checkpoints $X = 10^2, 10^3, 10^4, 10^5, 10^6$.
2. **Test One-Object-Over-$\mathbb{Z}$ Stepanov Coupling Across Primes $p \le X$:**
   - Prime-by-prime Stepanov on $E(\mathbb{F}_p)$ reproduces Hasse ($|a_p| \le 2\sqrt{p}$), whose weighted sum $\sum_{p \le X} 2\sqrt{p}\log p \sim \frac{4}{3} X^{3/2}$ misses the Landau RH threshold $X^{1+\varepsilon}$ by a full factor of $\sqrt{X}$.
   - Analyze explicitly what happens when you attempt to build **one global auxiliary object over $\mathbb{Z}$** (e.g., a global polynomial $\Phi(x, y) \in \mathbb{Z}[x, y]$ or global jet matrix over $\mathbb{Z}$ vanishing to high order at the Frobenius-graph points $(x, f(x)^{(p-1)/2})$ across primes $p \in [X/2, X]$ simultaneously, or using the modular form $\eta(\tau)^2\eta(11\tau)^2$ / Hecke operators): compute the exact Siegel-lemma height/degree vs. vanishing-order balance and prove the sharp obstruction (or breakthrough scaling) compared to $X^{1+\varepsilon}$!

### Part 3 — Kernel-Verifiable Lean `4.34.1` Module (`Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean`)
Deliver **ONE complete, self-contained inline fenced ```` ```lean ```` code block** implementing `Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean` targeting pinned **Lean `4.34.1` + Mathlib `v4.34.1`** with:
- `import Mathlib`
- `import ArtinHolomorphy` *(bare import if referencing archive types, NO `statements_only.` prefix!)*
- `set_option autoImplicit false`, `set_option relaxedAutoImplicit false`, `set_option maxHeartbeats 1200000` (NEVER `0`)
- **ZERO `sorry`**, **ZERO custom `axiom`**, **ZERO uncoupled proxy structs**.

Prove cleanly in Lean:
1. **Exact $A_5$ Character Algebra & Rational-Class-Function Blindness Theorem:** On the exact 5 conjugacy classes `(1, 2, 3, 5A, 5B)` of $A_5$ (sizes `1, 15, 20, 12, 12`) over $\mathbb{Q}(\sqrt{5})$ (or exact `ℤ × ℤ` representation of $\mathbb{Z}[\frac{1+\sqrt{5}}{2}]$), prove:
   - Exact orthogonality of all 5 irreducible characters $\chi_1, \chi_3, \chi_3', \chi_4, \chi_5$;
   - $\chi_5 = \operatorname{Ind}_{A_4}^{A_5}(\psi_3)$ (or exact class-value verification of monomiality) and $\chi_3 + \chi_3' = \operatorname{Ind}_{D_5}^{A_5}(\varepsilon_{\mathrm{quad}})$ (taking values `(6, -2, 0, 1, 1)` vs `χ_3 + χ_3'` taking `(6, -2, 0, 1, 1)` — verify the exact class values of $L(s, \varepsilon_{F_{12}/F_6})$!);
   - **Rational-Class-Function Blindness:** Any function $F : \mathrm{Class}(A_5) \to \mathbb{R}$ that takes equal values on `5A` and `5B` (in particular every $\mathbb{Q}$-valued class function and every linear combination of permutation characters $\mathbf{1}_{A_5/H}$ for all subgroups $H \le A_5$) satisfies $\langle F, \chi_3 - \chi_3' \rangle = 0$ and $\langle F, \Theta \rangle = \langle F, \chi_4 \rangle$!
2. **Exact Reduction Theorem:** For integers $n_3, n_3', n_4, n_5, m$ with $n_3 + n_3' = m \ge 0$ and $n_5 \ge 0$, prove `(n_3 ≥ 0 ∧ n_3' ≥ 0 ∧ n_4 ≥ 0 ∧ n_5 ≥ 0) ↔ (|n_3 - n_3'| ≤ m ∧ n_4 ≥ 0)`, with both positive and negative concrete witnesses!
3. **Exact Altered-Table Integrality / Counterfeit Certificate & `11a1` First-Primes Certificate:** Formalize the exact algebraic integrality condition on altered Frobenius counts from Part 1.2 (plus a concrete counterfeit table witness whose rational-class-function traces match the genuine cover while `n_3 = -1 < 0`!) and the exact first-primes verification of `a_p(11a1)` via the Legendre-symbol sum `∑_{x mod p} (f(x)/p)` for $p \in \{3, 5, 7, 13, 17, 19, 23\}$!

---

## Delivery Rules (Strict)
- Do **NOT** create `.zip` archives, do **NOT** rely on external downloads, and do **NOT** try to run `lake`/`elan`/`curl`.
- Put the entire Lean file in **ONE single closed ```` ```lean ```` block** clearly headed `Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean`, after your full Markdown report and tables.
- Clearly tag `[proved]` vs `[computed]` vs `[obstruction]` vs `[conjecture]`.
