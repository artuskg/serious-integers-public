# Wave 7 Slot W7-03 — Mixed Shimura Heisenberg/Jacobi Cutout Test (`[X,Y]=Z`, $\mathfrak{u}=0$ vs $\mathfrak{u}=\mathbb{Q}Z$) & Closing the Fermat Septic $X_7$ Singular Sextic / Higher-Degree Elliptic Boundary

You are attached the unmodified December 8, 2026 `statements_only.tar` archive (SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Background & Strategic Context (Verified Through Wave 6)
1. **Astra's Mixed Zilber–Pink Breakthrough (`[H,Z]=2Z`, 1D Mixed Datum):**
   - Inspect `statements_only/ZilberPinkConjecture.lean` and `statements_only/ZilberPinkHeights.lean` verbatim!
   - On the 1D integral Lie lattice $\langle H, Z \rangle$ with $[H,Z]=2Z$, grading element $w=H$, and $\mathfrak{u}=0$, Astra proved directly against the unmodified archive definitions:
     - The mixed `OptimalBound` holds with explicit linear bound $C_s(\delta) = 1 + s\delta$ (`∀ V` closed in $\mathbb{C}^\times$);
     - **Quantifier Obstruction to Fixed-Model Integer Specialization:** At $M=1, \delta=2$, the pencil $U_1 - \lambda$ ($\lambda \in \mathbb{C}^\times$) produces **uncountably many** distinct fibres at modular weight $0$, whereas ANY fixed finite-coordinate model $\theta$ in `ZilberPinkHeights.lean` admits only **countably many** `CutOutOverIntegers` sets as the integer height bound $b$ varies! Thus uncountably many complex fibres escape direct substitution into `ZilberPinkHeights.HeightsAtMost`.
   - **Next Falsifiable Step (Astra's Wave 7 Proposal):** Lift from 1D $[H,Z]=2Z$ to the **higher-dimensional Heisenberg / Jacobi datum** with weight-1 part $[X,Y]=Z$ (weights $1,1,2$ under $w$, acted on by $\mathfrak{sl}_2$) AND compare $\mathfrak{u} = 0$ versus $\mathfrak{u} = \mathbb{Q}Z$!
2. **Fermat Septic $X_7 : x_0^7 + x_1^7 + x_2^7 + x_3^7 = 0$ (`FourTermEquation.lean`) After `W6-06`:**
   - **Important Lean 4 Parser Caution:** In Lean `4.34.1` + Mathlib `v4.34.1`, `∑` binds TIGHTER than `+` (precedence `67 > 65`), so do NOT misread `∑ w ∈ S, f w + g` as `∑ w ∈ S, (f w + g)`.
   - On `FourTermEquation.lean`, `W5` + `W6-06` ruled out planar curves of genus $\le 2$ (7,169-plane census), Klein-four quartics, general nonplanar elliptic quartics (via axis-avoidance for $d<7$, 147-line intersection lattice, and three pair-ratio maps — to be independently audited!), and smooth nonplanar rational sextics.
   - The **exact remaining geometric survival window** on $X_7$ is: (i) **singular nonplanar rational sextics** ($d=6, p_g=0$, $2e + s_2 + R = 0$ on the reduced 7th-power Wronskian), and (ii) **nonplanar elliptic curves of degree $d \ge 5$** (starting with $d = 5$ and $d = 6$, especially $d=5$ quintic elliptics in $\mathbb{P}^3$)!

## Your Three Concrete Falsifiable Research Targets

### Target 1: Complete Analysis of the Heisenberg / Jacobi Mixed Shimura Datum ($[X,Y]=Z$, $\mathfrak{u}=0$ vs $\mathfrak{u}=\mathbb{Q}Z$)
Construct the explicit mixed Shimura datum directly matching `statements_only/ZilberPinkConjecture.lean` (`LieLattice`, `Pure`, `Grading`, `Domain`, `Frame`, `IsForm`, `Small`, `Index`, `CutOut`, `OptimalBound`) and `statements_only/ZilberPinkHeights.lean`:
- Integral Lie lattice $\mathfrak{g}_{\mathbb{Z}} = \mathfrak{sl}_2(\mathbb{Z}) \ltimes \mathcal{H}_{\mathbb{Z}}$ where $\mathcal{H}_{\mathbb{Z}} = \mathbb{Z}X \oplus \mathbb{Z}Y \oplus \mathbb{Z}Z$ has Heisenberg bracket $[X,Y] = Z$ (and grading element $w$ assigning weights $0$ on $\mathfrak{sl}_2$, $1$ on $X, Y$, and $2$ on $Z$, or the exact minimal graded nilpotent/solvable subdatum satisfying every literal archive predicate in `ZilberPinkConjecture.lean` — check EVERY predicate verbatim against `ZilberPinkConjecture.lean`!).
- **Decisive Questions:**
  1. Verify every literal axiom of `ZilberPinkConjecture.lean` on both (a) the solvable/Heisenberg subdatum and (b) the full Jacobi $\mathfrak{sl}_2 \ltimes \mathcal{H}$ datum (checking the Killing form, centrality of $\mathfrak{u}$, compatible complex structure $J$ on the weight-1 plane, arithmetic group $\Gamma$, and `IsForm.bdd`).
  2. Explicitly compute the space of `IsForm` sections at complexity $\delta$ in BOTH regimes:
     - **Regime A ($\mathfrak{u} = 0$):** Where distinct central characters $\chi_Z$ may be summed!
     - **Regime B ($\mathfrak{u} = \mathbb{Q}Z$):** Where `ZilberPinkConjecture.lean` enforces character equality on $\mathfrak{u}$ (disallowing mixing distinct central indices — i.e., genuine **Jacobi forms of fixed index $m$**!).
  3. **Test `OptimalBound` & Component Complexity:** For arbitrary complex-coefficient pencils of bounded complexity $\delta$ on this Jacobi datum, either derive an explicit uniform optimal-component bound $C_s(\delta)$ (comparing with `ack 26 (δ+s+1)`), OR exhibit an explicit family / quantifier mismatch demonstrating a gap between `ZilberPinkConjecture.MixedShimura.OptimalBound` and `ZilberPinkHeights.MixedShimura.HeightsAtMost`!

### Target 2: Attack the Remaining Fermat Septic $X_7$ Survival Window (Singular Nonplanar Rational Sextics & Degree-5/6 Nonplanar Elliptics)
On the Fermat septic surface $X_7 : x_0^7 + x_1^7 + x_2^7 + x_3^7 = 0 \subset \mathbb{P}^3_{\overline{\mathbb{Q}}}$:
1. **Singular Nonplanar Rational Sextics ($d = 6$, $p_g = 0$):**
   - A degree-6 nonplanar rational curve $C \subset X_7$ parameterized by coprime degree-6 polynomials $(f_0, f_1, f_2, f_3)$ satisfies $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$ with reduced Wronskian constraint $2e + s_2 + R = 0$ (meaning **zero** excess ramification, **zero** pair-sum coincidences $f_i^7 + f_j^7$ sharing extra factors, and **zero** residual Wronskian vanishing!).
   - **Decisive Question:** Does $2e + s_2 + R = 0$ force an explicit algebraic contradiction for ALL nonplanar rational sextics (singular included!), OR can you exhibit an explicit singular nonplanar rational sextic on $X_7$ (which would be a GENUINE geometric counterexample / exceptional curve on `FourTermEquation.lean` at $N=7$!)?
   - Check explicitly: (a) axis-avoidance ($d = 6 < 7$ forces $f_i, f_j$ pairwise coprime AND each $f_i$ has 6 simple roots? Check!), (b) every singular point of $C$ lies on at most how many of the 147 lines of $X_7$, (c) the exact Mason–Stothers / ABC-for-polynomials degree equality on $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$ (Belyi / Shabat / Wronskian rigidity!), and (d) whether `0 = 2e + s_2 + R` forces the three ratios $f_1^7/f_0^7, f_2^7/f_0^7, f_3^7/f_0^7$ to fail nonplanarity or collide!
2. **Nonplanar Elliptic Quintics ($d = 5, p_g = 1$) on $X_7$:**
   - Since $d = 5 < 7$, axis-avoidance STILL holds! Apply the 147-line intersection lattice + pair-ratio Riemann–Hurwitz + reduced Wronskian equation $(N-8)d = 6\gamma - 6 - 2e - s_2 - R \implies -5 = 0 - 2e - s_2 - R \implies 2e + s_2 + R = 5$ (check the sign and exact genus formula carefully!). Can nonplanar elliptic quintics be excluded completely as well, or what exact divisor/ramification profile survives?

### Target 3: Exact Lean `4.34.1` Formalization (`Wave7_MixedJacobi_ZP_And_SepticSextic.lean`)
Deliver a complete, standalone Lean `4.34.1` (+ Mathlib `v4.34.1`) file directly importing unmodified `ZilberPinkConjecture`, `ZilberPinkHeights`, and `FourTermEquation` (`set_option autoImplicit false`, `set_option maxHeartbeats 1600000`, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `*.statement`), formalizing:
1. The concrete 1D `[H,Z]=2Z` mixed datum AND the 3D Heisenberg `[X,Y]=Z` / Jacobi Lie lattice directly instantiating `ZilberPinkConjecture.MixedShimura.LieLattice` (exact Killing matrix, Jacobi identity, grading weights, centrality of $\mathfrak{u}=0$ and $\mathfrak{u}=\mathbb{Q}Z$, and positive/negative controls showing why $\mathfrak{u}=\mathbb{Q}Z$ blocks mixed central characters!);
2. The exact septic $X_7$ degree $< 7$ axis-avoidance / Mason–Stothers / reduced-Wronskian / singular-sextic & elliptic-quintic algebraic obstruction theorems (plus exact positive/negative controls, and direct specializations of `FourTermEquation.Arithmetic.PlaneOctic.OffLines`);
3. `#print axioms` for every exported theorem.

## Strict Delivery Requirements
- **Pure-Mathematical Filter Rule:** Judge strictly on mathematical proof, exact algebra, and verified computations.
- **NO `lake`, `elan`, `curl`, `.zip`, or external connectors.**
- **Mandatory Inline Output:** Include the **COMPLETE, VERBATIM** Lean file `Wave7_MixedJacobi_ZP_And_SepticSextic.lean` inside a single fenced ```` ```lean ```` block in your response.
