# Wave 16 `P0` Strand B / Axiom Z3 Attack (`W16-6P4`): `(IsLogarithmic, HasUnitMass)` $\longleftrightarrow$ `[2g, 4g]` `DiscLe` Duality, Coordinate-Free Arakelov Metric Reconstruction, and the Missing Global Axiom Over $\mathbb{Z}$

**Mission & Immutable End Goal.** We are reconstructing the **new foundational definition / theory of the integers** connecting all 41 unmodified Lean 4 files in the attached `statements_only.tar` (`SHA-256: fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). Treat the TAR as the sole ground truth for archive definitions; inspect exact line numbers and identifiers before making any claim.

**Compute & Tool Fallback Policy.** This is a **pure-mathematics + exact Python/SymPy** attack (do **NOT** attempt Lean `4.34.1` / Mathlib compilation; there is no Lean compilation requirement here). If Python/SymPy is available in your sandbox, run exact symbolic checks and report exact rational/integer outputs; if no code execution tool is available, supply complete, self-contained, line-by-line algebraic proofs with explicit rational certificates that can be checked mechanically. Never pause to ask whether to continue — complete the entire analysis in one turn.

---

## 0. Verified Context (What Is Already Known — Do NOT Re-Prove These)

1. **Local `dlog`-cone unification (Axiom Z1):** Over any valuation ring, the archive's four local integrality predicates (`IsIntegralForm`, `IsLogarithmic`, `IsDivisorialForm`, `smoothMultipliers`) collapse to one valuation-ring `dlog`-cone mechanism with typed witness domains. However:
   - `IsLogarithmic` on $\mathbb{Q}(s,t)$ is **not** the unit ball of any homogeneous seminorm (even with the ordinary triangle inequality), and rank 1 alone is insufficient ($\theta = ds + s\,dt$ has no nonconstant rational first integral under $D = \partial_t - s\partial_s$).
   - The local `dlog`-cone forms a **non-tensorial graded filtration** under wild reduction (e.g., on $E_2: y^2 = x^3 - x + 256$ at $p=2$, exact slope $7/8$ gives $I_1^{\otimes 8} \subsetneq I_8$).
2. **Cross-prime obstruction (Axiom Z2):** Pure bulk/brauer/Habiro/additive-conservation mechanisms over $\mathrm{Spec}\,\mathbb{Z}$ are mathematically obstructed from distinguishing oriented conjugacy classes ($5A$ vs. $5B$ in $A_5$, $W_\infty(\Phi; \rho_3 - \rho_{3'}) \equiv 0$, $25/28$ join–meet vectors monomial vs. $3/28$ reducing to $L(s, \rho_4)$).
3. **Global forward direction vs. holomorphic converse:**
   - The forward `Discs ⇒ Forms` inequalities (`HeightLe` / `DivisorHeightLe` $\implies$ `FormsLe` / `PolarFormsLe` via subharmonicity on the archimedean disc + Gauss valuation at finite places) are established on core curves and the explicit projective line.
   - Holomorphic `FormsLe(0)` does **not** imply `DiscLe(0)` on $(\mathbb{P}^1, \infty; 0, 1, 9)$ (`FormsLe` holds vacuously for all $m > 0, h \in \mathbb{R}$, while `DiscLe h ↔ log 9 ≤ h`).
   - On $E: y^2 = x^3 - 2x$ ($g=1$, pair $P_q = (E, q, \{O\})$), a uniform paper proof shows `IsDivisorDisc` at pole orders $2, 3$ alone forces an integral Weierstrass equation with $b_2 = -12\beta$, $c_4 = 96 r^4$, $\Delta = 512 r^{12}$ (completely immune to arbitrary higher-order uniformizer changes inside $\iota: A \to E((X))$), giving uniform two-sided `WeilOfDiscs` / `DiscsOfWeil` bounds over all $q \in E(\mathbb{Q})\setminus\{O\}$.
4. **Exact starter check on `SI-10` $(\mathbb{P}^1, \infty; 0, a, c)$ (`a + b = c`, $\gcd(a,b,c)=1$):**
   In `SharpMordellConjecture.lean` (`IsPolarForm`, `PolarFormsLe`, `IsLogarithmic`, `mass`, `CanonicalLe`, lines `88–106`, `218–228`, `407–450`), `CanonicalLe` / `PolarFormsLe` pairs:
   - **Finite places (`IsLogarithmic` / `IsIntegralForm`):** allows poles of order $\le m$ at $\Delta$ (log-canonical); at EVERY finite prime $p$, one of $a, c, c-a$ is a $p$-unit, so a single `dlog` witness $u \in \{(z-c)/z, (z-a)/z, (z-c)/(z-a)\}$ gives $\theta_p = (\text{unit})^{-m}(d\log u)^m$ with **exact $|\theta_p(0)|_p = 1$ (zero finite-place penalty at every prime $p$!)**.
   - **Archimedean places (`HasUnitMass` / `mass ≤ 1`):** forces poles at $\Delta$ to have order strictly $< m$ (klt $L^{2/m}$ integrability: $\int_{\mathbb{C}} |f|^{2/m}\,dA \le 1$). Taking $\eta_\infty = c_\infty (dz)^m / (z^{e_1}(z-a)^{e_2}(z-c)^{e_3})$ ($e_1+e_2+e_3=2m$, $0 < e_i < m$) yields $\log|\eta_\infty(0)| = (m-1)\log N + O_m(1)$ for $(0, 1, N)$ (so $\frac{1}{m}\log|\eta_\infty(0)| \to \log N = h_{\mathrm{Disc}}$ as $m \to \infty$) and $\frac{1}{3}\log|\eta_\infty(0)| = \log c + O(1)$ already at $m=3$ for balanced $abc$ triples ($a \sim b \sim c/2$).

---

## 1. The Four Decisive `P0` Questions (Answer Every Part with Exact Proofs or Explicit Counterexamples)

### Part 1 — Asymptotic `CanonicalLe` / `PolarFormsLe` $\Longleftrightarrow$ `DiscLe` Converse (Exact Duality or Genuine Gap?)
Examine the exact definitions of `FormsLe`, `PolarFormsLe`, `CanonicalLe`, `HeightLe`, `DivisorHeightLe`, and `Pair.DiscLe` in `SharpMordellConjecture.lean`. Define the asymptotic pluriform height of a pair $P = (C, x, \Delta)$ over $F$ by:
$$h_{\mathrm{Can},\infty}(P) := \limsup_{m \to \infty} \frac{1}{m}\inf\bigl\{h \in \mathbb{R} : \mathrm{CanonicalLe}(x, \Delta, m, h)\bigr\}$$
(and analogously $h_{\mathrm{Polar},\infty}(P)$ for `PolarFormsLe`, and $h_{\mathrm{Forms},\infty}(C,x)$ for `FormsLe` when $g \ge 2$).

1. **Genus $0$ (`SI-10` and general $\Delta = \{z_1, \dots, z_n\} \subset \mathbb{Q}$, $n \ge 3$):**
   - Rigorously verify or refine our starter calculation above on $(\mathbb{P}^1, \infty; 0, a, c)$ ($\gcd(a,b,c)=1$, $a+b=c$):
     - Does $\theta_p$ REALLY achieve $|\theta_p(0)|_p = 1$ at **every** finite prime $p$ under the literal archive quantifiers of `IsLogarithmic` AND `IsIntegralForm` (including every valuation ring $W$ extending $\mathbb{Z}_{(p)}$)? Check if any $p$-adic subtlety breaks it!
     - What is the **exact** upper and lower bound on $\frac{1}{m}\sup \mathrm{CanonicalLe}_m(\infty, \{0,a,c\})$ as a function of $m$, $a$, $c$? Does $h_{\mathrm{Can},\infty}(\infty; 0, a, c) = \log\max(|a|, |c|, |c-a|) + O(1) = h_{\mathrm{Disc}}(\infty; 0, a, c) + O(1)$ **uniformly** over all coprime $(a, c)$?
     - What about $n \ge 4$ points $\{z_1, \dots, z_n\} \subset \mathbb{Q}$ (testing `diffHeight` in `Pair.DiscLe` vs. `CanonicalLe`)? Can `CanonicalLe` miss a deep $p$-adic or archimedean cluster of 2 points inside $n \ge 4$ points, OR does it recover `diffHeight` up to $O_n(1)$?
2. **Genus $1$ ($E: y^2 = x^3 - 2x$, $P_q = (E, q, \{O\})$ for arbitrary $q \in E(\mathbb{Q})\setminus\{O\}$):**
   - Compute (or tightly bracket) $h_{\mathrm{Can},\infty}(P_q)$ vs. $w_q = \frac{1}{4}h_{\mathbb{P}^1}(x(q)^2/2)$ and `discHeight(P_q)` uniformly in $q \in E(\mathbb{Q})\setminus\{O\}$!
   - **Key test:** Since $K_E(O) = \mathcal{O}_E(O)$ has $h^0(E, \mathcal{O}_E(m O)) = m$, test whether the placewise local supremum $\sum_v \log M_v(m)$ of `CanonicalLe` on $(E, q, \{O\})$ **recovers** the Weil height $w_q$ (proving the **converse `CanonicalLe_∞ ⇒ DiscLe`** on $E(\mathbb{Q})$!), **OR** exhibits an explicit gap / discrepancy (e.g., from independent local choices $\eta_\infty \ne \theta_p$, from wild $p=2$ reduction of $E$, or from the restriction `finrank F E = 1` vs. arbitrary base-change $E/F$ in `CanonicalHeightWith`!).
3. **Genus $2$ ($C: y^2 = x^5 - x$ at $\infty$, and bad-reduction / wild-reduction test):**
   - Does `FormsLe` (`HasUnitMass` + `IsIntegralForm`, holomorphic, no boundary $\Delta$) recover `HeightLe` up to $O(1)$ as $m \to \infty$, OR can `FormsLe` strictly under-report `HeightLe` when base-change `[E:F] > 1` is needed to reach the stable model (recall the $7/8$ vs. $3/4$ dyadic jump and `I_1^{\otimes 8} \subsetneq I_8`!)?
   - Explicitly test how **base change** $E/F$ enters `CanonicalHeightWith` (line `446–450`) and `HeightWith` (line `306–311`): why does Alpöge universally quantify over ALL number fields $E/F$ in `HeightWith`/`PoleHeightAt`/`CanonicalHeightWith` (`m * finrank F E * bound S ...`)?! Prove what happens to $\frac{1}{[E:F]} \log M_v(m)$ under ramified base change $E/F$ (specifically under $2$-adic wild reduction like $E_0: y^2 = x^3 - x$ or $E_2: y^2 = x^3 - x + 256$!).

### Part 2 — Generalizing Coordinate-Free `[2g, 4g]` Pole-Elimination from $g=1$ to $g=2$ (Why `[2g, 4g]`?)
In `SharpMordellConjecture.lean:47–50, 178–181`, `IsDisc` and `IsDivisorDisc` require monic Laurent witnesses at every pole order $k \in [2g, 4g]$ with all coefficients $|a_n|_v \le 1$.
1. On $C: y^2 = x^5 - x$ ($g=2$, pointed at $\infty$, Weierstrass semigroup $\langle 2, 5\rangle$), notice our verified identity for `[2g, 4g] = [4, 8]`:
   $$U_4 \sim r^4 x^2,\quad U_5 \sim r^5 y,\quad U_6 \sim r^6 x^3 \implies U_4 U_6 - U_5^2 = r^{10} x + \dots, \quad (U_4 U_6 - U_5^2)^2 \sim r^{16} U_4.$$
   - Carry out the **exact** coordinate-free pole elimination for an arbitrary `IsDisc 2 v ι r` witness on $y^2 = x^5 - x$ (arbitrary higher-order uniformizer change $\iota$, arbitrary number field $E/\mathbb{Q}$)! Prove an explicit **uniform lower bound** on `HeightLe 2 A` (and/or `DivisorHeightLe` for a marked family on $y^2 = x^5 - x$ or $y^2 = x^5 + a x + b$) invariant under all higher-order reparametrizations inside $\iota$!
   - Generalize to an arbitrary genus-$2$ hyperelliptic curve $y^2 = x^5 + c_3 x^3 + c_2 x^2 + c_1 x + c_0$ (including cases where $c_1 = 0$ so $U_4 U_6 - U_5^2$ drops in order!): show how the full `[4, 8]` window recovers the Igusa–Clebsch invariants $I_2, I_4, I_6, I_{10}$ (specifically $I_{10} = \text{const} \cdot r^{?}$) with explicit coefficient bounds, **OR** identify the exact degeneration/obstruction if `[4, 8]` misses any invariant!
2. **Structural reason for `[2g, 4g]`:** Prove mathematically why `[2g, 4g]` is the minimal uniform pole-order window across ALL pointed smooth curves $(C, x)$ of genus $g$ (both Weierstrass and non-Weierstrass points) that guarantees generation of the coordinate ring $A$ and uniform control of its integral models / Arakelov height, and compare this directly against `(IsLogarithmic, HasUnitMass)`.

### Part 3 — Reverse-Engineering the Foundational Theory of $\mathbb{Z}$ Behind `(IsLogarithmic, HasUnitMass)`
Look across ALL files in `statements_only.tar` that use `IsIntegralForm` / `IsLogarithmic` / `HasUnitMass` / `IsDivisorDisc` / `smoothMultipliers` / `IsDivisorialForm` (`SharpMordellConjecture`, `EffectiveMordell`, `HeightConjecture`, `BombieriLangHeights`, `BogomolovMiyaokaYau`, `EffectiveFaltings`, `AbcInequality`, etc.).
1. **Model-Free Arakelov Geometry Theorem / Obstruction:**
   - Is the pair **(Axiom Z1: Riemann–Zariski `dlog`-cone, Axiom Z3: archimedean $L^{2/m}$ `HasUnitMass`)** mathematically equivalent to a **model-free, uniformization-free Arakelov metric** on pluricanonical/log-pluricanonical bundles over $\mathbb{Z}$?
   - Specifically, prove the exact comparison (or gap!) between:
     - **Non-archimedean:** `IsLogarithmic` / `IsIntegralForm` vs. the minimal regular / semistable log-canonical Néron lattice $\Gamma(\mathcal{C}, \omega_{\mathcal{C}/\mathcal{O}_v}(\mathcal{D})^{\otimes m})$ (especially under wild reduction!).
     - **Archimedean:** `HasUnitMass` ($\int |\eta|^{2/m} \le 1$, i.e., $L^{2/m}$ Bergman/Kobayashi volume) vs. the hyperbolic Poincaré metric and the $L^2$ Arakelov/Petersson metric (why is exponent $2/m$ — scale-invariant area — forced instead of $2$?).
2. **Where does the actual global arithmetic inequality (`DivisorFormsAt` / `SharpMordell` / `abc`) come from?**
   - Observe that in `CanonicalLe` / `PolarFormsLe`, the local witnesses $\eta_v, \theta_v \in V_m = H^0(C_F, (K_C + \Delta)^{\otimes m})$ are chosen **independently** at each place $v$, so the sharp `CanonicalLe` value is a **purely placewise sum** $\sum_v \log M_v(m)$ of local extremal evaluation norms on $V_m$.
   - On `SI-10` $(\mathbb{P}^1, \infty; 0, a, c)$, our starter shows `CanonicalLe` ALREADY equals the `abc` height $\log c$ while `bound S` equals $(1+\varepsilon)\log\mathrm{rad}(abc) + B$.
   - Therefore, **what exact global property of $\mathbb{Z}$ (beyond local valuation rings and local $L^{2/m}$ volumes!) is required to bound $\sum_v \log M_v(m)$ by $(1+\varepsilon)\,\mathrm{primeSum}(S)$?** Can this global property be stated purely as a **positivity / curvature / global-section-coupling axiom** on the pair `(IsLogarithmic, HasUnitMass)`, and how does it avoid the known `SI-06` jet-colength ($d\binom{m+1}{2}$) and `SI-08`/`SI-09` additive-conservation barriers?

### Part 4 — Cross-Pillar Test (Axiom Z4: Can `(IsLogarithmic, HasUnitMass)` Couple Across Primes $p \ne q$?)
Apply our **Hardened 5-Point Acceptance Gate** to test whether the `(IsLogarithmic, HasUnitMass)` + `[2g, 4g]` architecture has ANY mathematical bridge to the analytic/spectral leg (`ExtendedRiemannHypothesis`, `ArtinHolomorphy`, `DedekindConjecture`):
1. **Gate 1 (Non-factorizable $p \ne q$ coupling):** Does `HasUnitMass` (archimedean $L^{2/m}$ integration) or the global rational section space $V_m$ create a genuinely non-factorizable coupling between distinct finite primes $p \ne q$, OR does placewise independence $\sum_v \log M_v(m)$ prove a clean structural separation from cross-prime cancellation $B_X = \sum_{p \ne q} \log p\log q\,f(g_p)\overline{f(g_q)}$?
2. **Gate 2 (Oriented data):** Does `(IsLogarithmic, HasUnitMass)` preserve oriented sign/conjugacy data ($J_\pm$ / $5A$ vs. $5B$), or does taking norms $|\cdot|_v$ and $|\eta|^{2/m}$ erase orientation?
3. **Gate 3 (Non-tautological consequence):** State ONE concrete mathematical theorem or explicit counterexample/impossibility theorem proved in this report that beats `SI-06` or formally rules out a named bridge class.
4. **Gate 4 (Disjunctive $\mathbb{F}_{q^r} \to \mathbb{Z}$ vs. char-0 archimedean):** Explicitly explain how `IsLogarithmic` + `HasUnitMass` behaves over $\mathbb{F}_q[t]$ (where the place at $\infty$ is non-archimedean — so `HasUnitMass` has NO direct char-$p$ integral counterpart, OR maps to a non-archimedean sup-norm — and where `abc` IS proved via Mason–Stothers / differentiation!) vs. over $\mathbb{Z}$ (where `HasUnitMass` is genuinely archimedean!). **CRITICAL:** What breaks when transporting Mason–Stothers / `dlog` differentiation from $\mathbb{F}_q[t]$ to `(IsLogarithmic, HasUnitMass)` over $\mathbb{Z}$?
5. **Gate 5 (Unification vs. Sharp Separation):** Deliver an explicit mathematical verdict: either exhibit a concrete non-tautological operator linking `(IsLogarithmic, HasUnitMass)` to cross-prime positivity, **OR** prove a precise obstruction theorem specifying the minimal missing axiom (beyond Z1 + Z3) that any unified foundational theory of $\mathbb{Z}$ MUST supply.

---

## 2. Output Format & Verification Hygiene

Structure your reply cleanly into:
1. **Executive Verdict & Table of Proved / Refuted / Open Claims** (explicitly marking every claim `PROVED`, `COMPUTED`, `REFUTED`, or `OPEN`).
2. **Part 1:** Exact `SI-10` / $g=0$ proof (`CanonicalLe` / `PolarFormsLe` vs. `DiscLe`), $g=1$ ($y^2 = x^3 - 2x$) comparison, $g=2$ & ramified base-change $E/F$ analysis.
3. **Part 2:** Exact $g=2$ `[4, 8]` coordinate-free pole elimination (with explicit rational bounds & invariant formulas) and the structural proof of why `[2g, 4g]` is forced.
4. **Part 3:** Exact dictionary/gap between `(IsLogarithmic, HasUnitMass)` and Arakelov geometry + identification of the missing global axiom for `DivisorFormsAt` / `abc`.
5. **Part 4:** 5-Point Gate evaluation (especially the $\mathbb{F}_q[t]$ Mason–Stothers vs. $\mathbb{Z}$ `HasUnitMass` contrast) + **Explicit List of Uncertainties & Load-Bearing Claims** (so our cross-family auditor can target every subtle step).

Do not include any personal emails, local filesystem paths, or unverifiable claims; every archive reference must quote the exact filename and line range from `statements_only.tar`.
