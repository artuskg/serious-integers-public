# Stage-B Campaign 02 (Front 2A — Complete Architecture of Controlled Specialization & Terminal Comparison for Vojta / Relative `abc`)

**Premise & Ground Rules:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` (`AbcInequalityFields.lean`, `AbcInequalityRelative.lean`, `VojtaConjecture.lean`, `BombieriLangHeights.lean`) are mathematically sound. We are in **Stage B (active construction & theorem proving)**. Do **NOT** dismiss any construction based on Mathlib availability or formalization effort—ONLY mathematical contradictions, explicit counterexamples, and proved obstructions count. Deliver complete proofs, explicit calculations, runnable SymPy verification code, and a Lean 4 interface blueprint in one thorough response.

---

## Verified Building Blocks & Exact Obstructions
1. **Bounded-relation pre-selection (`B02`):** On $(0,1,N,N+1,\infty)$ ($N \ge 2$ even), the bounded-relation hull $I_g(N,N+1)=(Y-X-1)$ ($N>4^g-1$) kills the bad normal $d(Y-X-1)$ before inspecting metrics, leaving $K_N = q_N q_{N-1} q_{N+1}\mathbb{Z}(1,1)$ with $\widehat{\deg} K_N = \log \operatorname{rad}(N(N^2-1)) - 2\log N + O(1)$.
2. **One boundary, one different at first order (`B03`, `B04`):** Over a DVR $R$, $\pi d \det J = \pi\det K + w\operatorname{adj}(K)v \in R$; intrinsically $T_{F,S} = \mathbb{L}^{\log}_{(\operatorname{Spec}\mathcal{O}_F, M_S)/\mathbb{Z}}$ has $\log N(\operatorname{Fitt}_0 H^0(T_{F,S})) = \log|D_F| + \sum_{v\in S}\log Nv$. Setting $J_y = \operatorname{Det}\operatorname{fib}(y^*\mathbb{L}^{\log}_{\mathcal{X}/\mathbb{Z}} \to T_{F,S})$, its negative degree is $d_F + N_S(y) - h_{K_X+D}(y) + O(1)$.
3. **Hard mathematical tests any candidate MUST pass:**
   - **Specialization-index trap:** $\mathbb{Z}[T]/(T^2-N^2)$ has presentation different $2N$ vs. field discriminant $1$; saturation before specialization does NOT guarantee saturation after specialization.
   - **Higher-jet quadratic different:** Under $t=x^e$, divided-derivative Wronskians lose $d^{-n(n-1)/2}$.
   - **Gram non-composability & Fibonacci global splitting:** $L=(3,4)^t$ separates integral retraction $(-1,1)$ ($\|\cdot\|=\sqrt{2}$) from orthogonal $L^*/25$ ($\|\cdot\|=1/5$, denominator 5, spurious $1/625$); consecutive Fibonacci pairs $(F_m, F_{m+1})$ split with unit norm locally everywhere finite yet require global Bézout norm $\gg F_m$.
   - **Fixed-rational-detector wall (`CB22–23`):** Every fixed rational scalar detector $L=\mathcal{O}(\{0\}) \to \mathcal{O}_X^N$ suffers linear finite-place pole loss $\ge mh - O(1)$ on balanced triples ($7p^n+1$).
   - **Étale codifferent linear-trace no-go (`TN2`):** Linear trace optimization from finite étale codifferents loses $\frac{1}{2}\log(N d_{\min})$ rather than closing $-\widehat{\deg} T = \log(c/R) + O(1)$.

---

## Ambitious Four-Part Deliverable (Attack All Four Thoroughly!)

### Part 1 — Construct an Adaptive / Multi-Twist Terminal Comparison on $(\mathbb{P}^1, \{0,1,\infty\})$
Inspired by Alpöge's verified Nov 2026 GRH `TwistedLattice` trick (applying the product formula to ONE global scalar $G_1$ factored across *different* regular twists $\xi_\iota$ at different finite places) and $\operatorname{Fact}_{\mathcal{O}}(P^\circ)$ ($\beta_\xi \Theta_\xi = P^\circ$ with actual integral maps, never Gram inverses):
- Construct the sharpest concrete candidate for a nonzero map $u : J_y^{\otimes w} \to L_y$ (or multi-twist family of integral factorizations $\beta_\xi \Theta_\xi = P^\circ$) on $(\mathbb{P}^1, \{0,1,\infty\})$ targeting
  $$\frac{\widehat{\deg} L_y + \sum_v n_v \log^+\|u\|_v}{w} \le \varepsilon h_A(y) + C_\varepsilon.$$
- Test it explicitly on **three concrete stress families**: (i) $y_N = (N^2-1)/N^2$ (even $N$), (ii) balanced triples $a + b = c$ with $c = 7p^n + 1$, and (iii) consecutive Fibonacci triples / splitting $(F_m, F_{m+1})$.
- Show **exactly** where your construction beats `CB22–23` and `TN2`—or prove a sharp quantitative no-go theorem for the entire class of multi-twist integral factorizations you constructed!

### Part 2 — Saturation After Specialization & Removing the Power-Basis Index in Relative `abc`
In `AbcInequalityRelative.lean:25-37`, relative `abc` pays $(1+\varepsilon)(\mathrm{rad}_F(x) + d_F)$ with **no** $[\mathcal{O}_F : \mathcal{O}_k[x]]^2$ power-basis index, AND holds for non-primitive $x \in F$ via the exact tower identity $(\mathrm{rad}_F + \eta_F) - (\mathrm{rad}_E + \eta_E) \ge 0$.
- Construct an explicit normalization/saturation functor (either via integral-closure trace lattices, stacky permutation conductors $[(\mathbb{P}^1)^r/S_r] \to BS_r$, or Fitting ideals of normalized relative differentials) that survives the $\mathbb{Z}[T]/(T^2-N^2)$ trap and generalizes to arbitrary dimension $n$ without paying $d^{-n(n-1)/2}$ higher-jet ramification!

### Part 3 — Explaining the Two Quantitative Signatures in `AbcInequalityRelative.lean`
Now check whether your construction explains:
1. Why $E_{\mathrm{relative}}(r,n) = 2^{Q^2}$ equals $E_{\mathrm{slope\text{-}one}}(t) = 2^{2^{13}(t+2)}$ at exact accuracy $t+2 = Q^2/8192$ ($Q = (r+3)!^{80}(n+2)$), and
2. Why slope $2+\varepsilon$ (`SlopeTwoExplicit`) is single-exponential with fixed $E = 2^{60}$, whereas slope $1+\varepsilon$ (`SlopeOneExplicit`) has double-exponential $C = 2^{2^{2^{16}(t+2)}}$ and $E = 2^{2^{13}(t+2)}$ (doubling 8192 times per unit of $t$, ruling out Kummer/Belyi cover amplification).

### Part 4 — Exact SymPy Verification Code & Lean 4 Target Statement
Provide runnable Python/SymPy verification code for all concrete stress-family checks in Parts 1–2, plus the exact Lean 4 signature of the single missing global comparison theorem isolated by your attack.
