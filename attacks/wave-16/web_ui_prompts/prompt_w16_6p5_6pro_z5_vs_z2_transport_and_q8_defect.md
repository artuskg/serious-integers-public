# Wave 16 `P0` Synthesis Attack (`W16-6P5`): The Remaining Three Frontiers — Axiom `Z5` (Base-Direction Derivation), Axiom `Z2` (Full Functional-Equation Rigidity on $F_{12}$ & Even-Icosahedral $\rho_4$), and the `+1/8` Dyadic `Q_8` Anomaly

**Mission & Immutable End Goal.** We are reconstructing the **new foundational definition / theory of the integers** connecting all 41 unmodified Lean 4 files in the attached `statements_only.tar` (`SHA-256: fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). Treat the TAR as the sole ground truth for archive definitions; inspect exact line numbers and identifiers before making any claim.

**Compute & Tool Fallback Policy.** This is a **pure-mathematics + exact Python/SymPy** attack (do **NOT** attempt Lean `4.34.1` / Mathlib compilation). If Python/SymPy is available in your sandbox, run exact symbolic checks and report exact rational/integer outputs; if no code execution tool is available, supply complete, self-contained, line-by-line algebraic proofs with explicit rational certificates. Never pause to ask whether to continue — complete all three parts in one turn.

---

## 0. Verified Wave 16 Frontier (All Proved & Double-Checked — Do NOT Re-Prove These)

1. **Local Arithmetic-Geometric Leg (`Z1 + Z3`) Is Now Solved & Dualized:**
   - **Axiom `Z1` (`IsIntegralForm` / `IsLogarithmic` / `IsDivisorialForm` / `smoothMultipliers`):** Unified into one valuation-ring `dlog`-cone with typed witness domains (`SharpMordellConjecture.lean:88–94, 412–415`, `BombieriLangHeights.lean:156–159`, `HeightConjecture.lean:153–162`). Over $\mathbb{Q}_2$, **every** minimal curve in the entire `(Kodaira III, v_2(\Delta)=6, f_2=5, Sw_2=3)` stratum ($B \equiv 3, C \equiv 0 \pmod 4$) has exact slope $\alpha(E, 2) = 7/8$, with root-stack graded ring $R_{7/8} = \mathbb{Z}_2[A,C]/(A^8 - 2C)$ ($I_1^{\otimes 8} \subsetneq I_8$) and global $\mathbb{Q}$-rational witnesses ($\Delta_{\mathrm{glob}}(m, \mathbb{Q}/\mathbb{Q}) = 0$). On 6 of 7 certified cells, $\alpha = \mathrm{stable} + \mathrm{Sw}/12$, failing **only** on the `Q_8` stratum `(III, 6)` by exactly **`+1/8`** ($3/4$ vs. $7/8$).
   - **Axiom `Z3` (`HasUnitMass` $L^{2/m}$ archimedean volume):** Pairing `IsLogarithmic` (log-canonical finite places) with `HasUnitMass` (klt archimedean $L^{2/m}$ volume) gives an exact model-free Arakelov height: on genus 0 (`SI-10`, coprime $a+b=c$), every finite place achieves $|\theta_p(0)|_p = 1$ (zero finite penalty), and $\frac{1}{m}\inf h_{\mathrm{CanonicalLe}_m} = \mathrm{diffHeight} - \frac{1}{2}\log J_m = \log H - \frac{1}{2}\log(1 + \log(H/\delta)) + O(1)$, proving **`DivisorFormsAt 0 3 ⟺ abc`** (both directions, up to $\varepsilon$).
   - **Conductor Blindness Lemma:** Because $(M_v(m))_v$ depends only on $(H, \delta/H)$ on `SI-10`, local `(Z1 + Z3)` is provably blind to `primeSum(S)` (`N = 3^{2^k}` vs. Bertrand prime $p \in (N, 2N]$ differ by $\le \log 2$ in local profiles while log-conductors diverge by $\ge (k+1)\log 2 - \log 3$). What separates `(Z1 + Z3)` from `abc` / `SharpMordell` is **Axiom `Z5`**: a global, nonlinear, **base-direction** arithmetic Kodaira–Spencer axiom over $\mathbb{Z}$ (where $\mathbb{F}_q(t)$ has global $d/dt$ and Mason–Stothers, $\mathbb{Z}$ has $\Omega_{\mathbb{Z}} = 0$).
2. **Analytic / Cross-Prime Leg (`Z2`) Is Now Sharply Reduced:**
   - For the totally real $A_5$ quintic $h(T) = T^5 - T^4 - 18 T^3 - 15 T^2 + 13 T + 3$ (discriminant $41959^2$, splitting field $L_h$, totally real $c_\infty = 1$, unique ramified prime $p = 41959$ with $D_{41959} = I_{41959} \cong C_3$, and oriented 5-cycle labels $(5, 7, 11) \mapsto (-, +, -)$):
     - **Abelian `GL_1(F_{12})` reduction:** $L(s, \chi_3)/L(s, \chi_{3'}) = L(s, \xi_1, F_{12})/L(s, \xi_2, F_{12})$ over the degree-12 fixed field $F_{12} = L_h^{C_5}$, where $L_h/F_{12}$ is **everywhere unramified** with 4 split primes above $41959$.
     - **Killed escape routes (DO NOT re-propose these):**
       1. Weil archimedean bulk $W_\infty(\Phi; \rho_3 - \rho_{3'}) \equiv 0$ identically;
       2. Half-plane holomorphy on $\Re(s) > 1/2$ with planted positive-integer-order zeros (assuming GRH for $\zeta_{L_h}$) still permits $B_X = \Omega(X^{2\beta})$ for every $\beta \in (1/2, 1)$;
       3. Relative Habiro orders $\mathcal{W}_m(C)$ and $\widehat{\mathcal{W}}(C)$ obey $\varphi_p(z_p \bmod (1-\zeta_p)) \equiv z_1 \pmod{pC}$ and cannot realize $\varepsilon_p$ or $\varepsilon_p u$ ($u \ne 0$);
       4. Any conjugacy-class-only bi-prime kernel either breaks under independent local conjugation ($g_{11} \mapsto r g_{11} r^{-1}$ with $r = (25)(34) \in A_5$) or factorizes into rank-1 character products;
       5. For `DedekindConjecture.lean:10–20`, `25/28` $A_5$ join–meet cokernels are monomial (`3,241/3,481` ordered pairs unconditionally entire), while `3/28` (`240/3,481`) reduce to $\zeta_{K_h}/\zeta_{\mathbb{Q}} = L(s, \rho_4)$ where totally real $c_\infty = 1 \implies \det(\pm I_2) = +1$ blocks odd $\mathrm{GL}_2$ modularity.

---

## 1. The Three Decisive `P0` Frontiers (Complete All Three Rigorously)

### Part 1 — Frontier `Z5`: Can ANY Global Nonlinear Base-Direction Derivation Over $\mathbb{Z}$ Beat Conductor Blindness Without Smuggling `abc`?
In $\mathbb{F}_q(t)$, `DivisorFormsAt 0 3` holds because global $d/dt$ gives a Wronskian $a'b - ab' = a'c - ac'$ whose degree controls $\max\deg(a,b,c)$ via $\deg\mathrm{rad}(abc)$. Over $\mathbb{Z}$, $\Omega_{\mathbb{Z}} = 0$, and `(Z1 + Z3)` only differentiates in the **fibre** direction.

1. **Test concrete nonlinear base-direction candidates on `SI-10` (`(a, b, c)` coprime with $a + b = c$, especially $N = 3^{2^k}$ vs. prime $p \in (N, 2N]$):**
   - **Buium $p$-derivations $\delta_p(x) = (x - x^p)/p$:** Compute the exact Buium Wronskian $W_p(a, b) = a\,\delta_p(b) - b\,\delta_p(a)$ and logarithmic $p$-derivation $\delta_p(a)/a^p$ on coprime triples $a + b = c$. Does $W_p(a, b)$ detect $p \mid abc$ and beat Conductor Blindness **at individual primes $p$**? Prove explicitly what happens when you attempt to **aggregate across all primes $p$** (compute the exact cross-prime commutator $[\delta_p, \delta_q](n)$ for $p \ne q$ and check whether the archimedean height / Mahler measure supplies an archimedean partner $\delta_\infty$ or fails!).
   - **Global differential-equation / $p$-curvature / height-curvature lifts:** Can a global differential operator on $\mathbb{P}^1 \setminus \{0, 1, \infty\}$ (such as hypergeometric / Picard–Fuchs / Gauss–Manin / Arakelov curvature) or a nonlinear functional on $\{(v_p(a), v_p(b), v_p(c))\}$ produce a genuine conductor-sensitive upper bound for `DivisorFormsAt 0 3` that beats `SI-06` ($d\binom{m+1}{2}$) and avoids `SI-08`/`SI-09` additive conservation?
2. **Deliver a sharp theorem-level verdict:** Either exhibit a genuinely new non-tautological mathematical construction that passes all five gates (non-factorizable, orientation-compatible, beating `SI-06`, explaining $\mathbb{F}_q(t) \to \mathbb{Z}$, and not smuggling `abc`), **OR** prove a formal obstruction theorem pinpointing the exact algebraic/analytic property that every single-prime nonlinear derivation (like $\delta_p$) lacks when assembling a global Arakelov degree bound over $\mathbb{Z}$.

### Part 2 — Frontier `Z2`: Full Functional-Equation Rigidity on $F_{12}$ (`L(\xi_1)/L(\xi_2)`) & Even-Icosahedral Holomorphy (`L(s, \rho_4)`)
Every naive cross-prime mechanism (Habiro, relative Habiro, Weil archimedean bulk, half-plane holomorphy on $\Re(s) > 1/2$ with integer-order zeros, and conjugacy-class-only kernels) is now dead. Test the **ONLY TWO mechanisms still standing**:

1. **Full $s \leftrightarrow 1-s$ functional-equation + Weil-positivity rigidity on $F_{12}$:**
   - Our prior half-plane escape constructed $L_\sigma(s)$ holomorphic on $\Re(s) > 1/2$ with planted integer-order zeros at $\beta \pm i\gamma$ and $B_X = \Omega(X^{2\beta})$, **without** imposing a global functional equation $s \leftrightarrow 1-s$ or Weil explicit-formula positivity!
   - Analyze the **exact** Weil explicit formula for the two abelian Hecke $L$-functions $L(s, \xi_1, F_{12})$ and $L(s, \xi_2, F_{12})$ over the degree-12 field $F_{12}$ (noting $L_h/F_{12}$ is everywhere unramified and totally real, so compute the exact archimedean $\Gamma$-factors, root numbers $W(\xi_1), W(\xi_2)$, and analytic conductors of $\xi_1, \xi_2$!).
   - **CRITICAL TEST:** Notice that Weil's criterion asserts positivity for $L(s, \xi_1)$ and $L(s, \xi_2)$ **separately** ($W(\Phi * \widetilde{\Phi}; \xi_j) \ge 0$ for $j = 1, 2$), whereas the $5A/5B$ prime discrepancy $B_X$ tracks the **difference** $\xi_1 - \xi_2$ (whose archimedean bulk cancels!).
     - Does the **archimedean metric-distance kernel** $\widehat{\Phi}(\log(p/q))$ in the Weil explicit formula (which DOES couple distinct primes $p \ne q$ via $\log(p/q)$ and breaks local conjugation invariance!) give ANY non-trivial constraint on $B_X$ when applied to $L(\xi_1)$ and $L(\xi_2)$ separately (e.g., via Cauchy–Schwarz or Gram positivity on the $2 \times 2$ matrix of $\xi_1, \xi_2$), **OR** can you prove rigorously why separate positivity of $L(\xi_1)$ and $L(\xi_2)$ + their full functional equations still gives **zero** unconditional zero-free strip improvement beyond Hadamard–de la Vallée Poussin (and test whether fake Euler products obeying BOTH a full $s \leftrightarrow 1-s$ functional equation AND $\Omega(X^{2\beta})$ exist via Davenport–Heilbronn / Beurling / Selberg-class constructions)?
2. **Even-icosahedral holomorphy of $\zeta_{K_h}/\zeta_{\mathbb{Q}} = L(s, \rho_4)$ (the `3/28` `DedekindConjecture.Quotient` wall):**
   - Because $L_h/\mathbb{Q}$ is totally real ($c_\infty = 1$), every lift of $A_5 \subset \mathrm{PGL}_2(\mathbb{C})$ to $\mathrm{GL}_2(\mathbb{C})$ is **even** ($\det(c_\infty) = +1$), blocking classical odd $\mathrm{GL}_2$ modularity.
   - Test systematically whether **ANY** known group-theoretic / base-change / functoriality reduction (e.g., cyclic/solvable base change of $K_h$, $\mathrm{Sym}^n$, Rankin–Selberg of $\rho_2 \otimes \rho_2'$, or known theorems on totally real $A_5$ / Artin representations) proves holomorphy of $L(s, \rho_4)$ for this specific $A_5$ quintic — **OR** prove explicitly that every Brauer/solvable/base-change combination of monomial $L$-functions leaves a strict non-zero defect on $\rho_4$, confirming `DedekindConjecture.Quotient` on $K_h$ is a genuine open non-abelian functoriality wall strictly beyond `GL_1(F_{12})`!
3. **Cross-Pillar Bridge Question (`Z5` vs. `Z2`):** Can the inter-prime metric-distance coupling $\log(p/q)$ (from `Z2`) and the global nonlinear base-direction Kodaira–Spencer requirement (from `Z5`) arise from **one** concrete mathematical structure over $\mathbb{Z}$, OR are they structurally orthogonal (giving a sharp mathematical separation theorem between the Diophantine `Z1+Z3+Z5` engine and the spectral `Z2` engine)?

### Part 3 — Frontier `Z1`: Resolving the `+1/8` `Q_8` Wild-Dyadic Anomaly & Adjacent Dyadic Strata
1. **Exact Wild Inertia of $y^2 = x^3 - 2x$ (`SI-02`):**
   - On 6 of 7 certified cells, $\alpha(E, 2) = \mathrm{stable} + \mathrm{Sw}/12$ holds exactly — including $y^2 = x^3 - 2x$ ($\mathrm{stable} = 3/4, \mathrm{Sw} = 6 \implies 3/4 + 6/12 = 5/4 = \alpha$), $y^2 = x^3 + x$ (`II, 6`: $1/2 + 4/12 = 5/6 = \alpha$), and $y^2 = x^3 - x + 2$ (`II, 7`: $7/12 + 5/12 = 1 = \alpha$). The **only** known failure is the `(III, v_2(\Delta)=6, f_2=5, Sw_2=3)` stratum, where $\Phi = Q_8$ (lower breaks $(1, 3)$, upper breaks $(1, 3/2)$) and $\alpha = 7/8 = (3/4) + \mathbf{1/8}$.
   - **DECISIVE COMPUTATION:** Compute the **exact** inertia group $\Phi = \mathrm{Gal}(\mathbb{Q}_2^{\mathrm{nr}}(E[3])/\mathbb{Q}_2^{\mathrm{nr}})$, its lower and upper ramification filtrations, and its Swan conductor for **`y^2 = x^3 - 2x`**!
     - If $\Phi(x^3 - 2x) = Q_8$, then "`Φ = Q_8` causes `+1/8`" is **REFUTED**!
     - If $\Phi(x^3 - 2x) \ne Q_8$ (e.g., $\mathrm{SL}_2(\mathbb{F}_3)$ of order $24$ or cyclic/semidirect of order $16$ or $24$), derive the exact ramification-theoretic invariant separating `(III, 6)` from `x^3 - 2x`!
2. **Test the Adjacent `(II, v_2(\Delta)=6, f_2=6, Sw_2=4)` Stratum & One `I_n^*` Dyadic Cell:**
   - Compute exact $\alpha(E, 2)$ (with explicit lower-bound valuation + explicit upper-bound witness cover!) for:
     - **Non-CM `(II, 6, 6, 4)` control:** $y^2 = x^3 - 3x + 4$ (comparing with CM $y^2 = x^3 + x$, which has $\alpha = 5/6$ — does the entire `(II, 6, 6, 4)` stratum have $\alpha = 5/6$?), AND
     - **One dyadic `I_n^*` (or `IV` / `III^*`) wild cell** (e.g. $y^2 = x^3 + 4x$ or $y^2 = x^3 + 2x^2 + 2x$, computing its exact `(Kodaira, v_2(\Delta), f_2, Sw_2)`, inertia $\Phi$, and exact $\alpha(E, 2)$!).
   - Test whether the `+1/8` anomaly occurs ONLY on `(III, 6)` or recurs on another stratum — and propose (and test against ALL certified cells!) a sharp candidate universal formula for $\alpha(E, 2)$ in terms of the filtered inertia / minimal regular model / root-stack data!

---

## 2. Output Format & Mandatory Dual-List Hygiene

Structure your response cleanly with:
1. **Executive Verdict Table** (marking every claim `PROVED`, `COMPUTED`, `REFUTED`, or `OPEN`).
2. **Part 1 (`Z5` Base-Direction Derivations & Global Obstruction)** with explicit SymPy calculations on `SI-10`.
3. **Part 2 (`Z2` Functional-Equation Rigidity on $F_{12}$, Even-Icosahedral $\rho_4$, and `Z5` vs. `Z2` Separation/Bridge)**.
4. **Part 3 (`Z1` Exact Inertia of $y^2 = x^3 - 2x$, Non-CM `(II, 6)` $y^2 = x^3 - 3x + 4$, Wild `I_n^*` Cell, and Universal $\alpha(E, 2)$ Law)**.
5. **Mandatory Dual-List Section:**
   - **List A — Technical Uncertainties:** Every subtle step, ramification edge case, analytic tail, or unproven assumption you are not 100% certain of.
   - **List B — High-Impact Load-Bearing Claims:** The 3–6 exact theorems/computations/obstructions in your reply that most affect our Wave 16/17 architecture and require independent cross-family verification.

Do not include any personal emails, local filesystem paths, or unverifiable claims; every archive citation must quote exact filenames and line numbers from `statements_only.tar`.
