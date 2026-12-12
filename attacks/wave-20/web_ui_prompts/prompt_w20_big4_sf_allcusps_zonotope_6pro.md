# W20-BIG4-6PRO — The `Axiom D` / `ABC` Modular-Curve Crucible: All-Cusps Window Scaling (`T9`), Sol's Zonotope Containment & Weighted Deficit LP, Weight-2 Covering Radius (`R-2.1`) & `N = 53,130` (4–6 Hour Subagent Architecture)

**Attached input:** `statements_only.tar` (`346,624` bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`), containing 41 unmodified Lean 4 files.

---

## 0. Foundational Mandate, Gate C Baseline, Phase Rhythm & 4-Hour Continuity Protocol

**Your task is foundational mathematical resolution of the modular-degree route (`m_f <<_ε N^{2+ε}` for squarefree Frey curves, tied to `AbcInequalityRationals.lean`, `AbcInequalityFields.lean`, and `SzpiroConjecture*.lean`), with zero tolerance for circularity.**

- **Starting Gate C Baseline:** All 6 universal anchors (`ABC`, `Axiom D / Modular Degree`, `ERH`, `ArtinHolomorphy`, `DedekindConjecture`, `GEOM / Vojta / BMY`) start at **`0 / 6` closed**.
- **HARD ANTI-CIRCULARITY GATE (MANDATORY FOR EVERY PART I THEOREM):**
  For **every** Part I theorem you prove, print explicitly:
  > **`Implies m_f ≤ ___ with no upper bound on m_f assumed: YES / NO.`**
  A lower bound on $D_f$, a frame constant, or a bound on $\operatorname{covrad}_\infty(\Lambda_{\mathrm{full}})$ alone is **`NO`**! Every existence argument MUST be run against **BOTH** known false regimes at `N = 53,130` — One-Cusp `(M_0 = 55,296, K = 118)` (where $t_f \ge 528$) AND All-Cusps `κ = 1/3` (`55,280` functionals, where $K \ge 1,485$) — naming the **exact step** that fails there! Make **NO** numerical claim about $D_f$ or covering radii at `N = 53,130` without an explicit matrix-free method.
- **Dual Success Functions:** (Part I) Complete self-contained proofs/obstructions with exact `statements_only/<File>.lean:lines` bindings and exact Python/SymPy certificates; (Part II) Public Mathematical Research Record (`H` Hypothesis, `S` Stress-Test, `M` Failure Locus + Surviving Lemma, `R` Smallest Residual Proof Obligation, `P` Pivot Decision).
- **Subagent Architecture & Phase Rhythm (`10% / 15% / 65% / 10%`):** Deploy **Subagents A–E** (`10%` Immersion, `15%` Adversarial Stress-Test, `65%` Deep Proofs, `10%` Hostile Audit & Record; if parallel workers are unavailable, run A–D sequentially with **E** gating after each pass; nothing enters List B without E's audit, and D re-derives independently from statements).
- **Unconditional `=== CONTINUATION_STATE ===` Protocol:** Emit `=== CONTINUATION_STATE ===` unconditionally right after Executive Verdict (before Part II), updating at each phase boundary, and print every Python script needed for Turn 2 in full inline so a Turn-2 continuation after an internal ~4-hour nudge resumes seamlessly.

---

## 1. Exact Self-Contained Frontier & Verified Notation

Let $N$ be squarefree, $\psi(N) = N\prod_{p\mid N}(1+1/p)$, $B = \lfloor\psi(N)/6\rfloor$, $g = D = \dim S_2(\Gamma_0(N))$, $\mathbb T = \mathbb T_{\mathbb Z}(N)$ the integral Hecke order, $f \in S_2^{\mathrm{new}}(\Gamma_0(N))$ a normalized rational elliptic newform with optimal modular degree $m_f$ (and $r_f = m_f$ at squarefree level, Agashe–Ribet–Stein). For window length $M$, let $a = (a_n(f))_{1 \le n \le M}$, $S_f(M) = \|a\|_1 = \sum_{n=1}^M |a_n(f)|$, $C$ a $\mathbb Z$-basis of the complementary cusp space (deleting the line $\mathbb Q f$) over $1 \le n \le M$, $V = \operatorname{row}_{\mathbb R} C$, $\Lambda = \ker C \cap \mathbb Z^M$, and **$\Lambda_0 = \Lambda_{\mathrm{full}}(M) = \{u \in \Lambda : a\cdot u = 0\}$** (the full relation lattice of $S_2(\Gamma_0(N))$). Set $r_M = \gcd\{a\cdot u : u \in \Lambda\}$, $D_f(M) = \inf_{v \in V} \|a - v\|_1$, $t_f = \min\{\|u\|_\infty : u \in \Lambda, a\cdot u \ne 0\}$, and $\kappa_f^{(1)} = \min\{\|u\|_\infty : u \in \Lambda, a\cdot u = r_M\}$. Petersson norms $\|\cdot\|$ use measure $dx\,dy$.

### Verified Results & Exact Obstructions
1. **Conditional SF Budget & Sol's Four-Term Chain (Proved):**
   If $T = \sum_{n\le M} u_n T_n = q e_f \in \mathbb T$ ($q \ne 0, \|u\|_\infty \le K$), then $m_f \mid q$ and $|q| \le K S_f(M) \ll_\varepsilon K M^{3/2+\varepsilon}$. With $M = N^{1+\beta+o(1)}$, $K = M^{\alpha+o(1)}$, the sufficient condition for $m_f \ll_\varepsilon N^{2+\varepsilon}$ is **$(1+\beta)(3/2+\alpha) \le 2$**, and
   $$\left\lceil \frac{r_M}{D_f} \right\rceil \;\le\; t_f \;\le\; \kappa_f^{(1)} \;\le\; \frac{r_M}{D_f} + \operatorname{covrad}_\infty(\Lambda_{\mathrm{full}}(M)).$$
2. **Exact-Cap Refutations at `N = 53,130` (High-$q$ Benchmark `121 + 48,234,375 = 48,234,496`, $q = 1.626$, $m_f = 1,579,253,760$):**
   - **One-Cusp Window 0 (`M_0 = 55,296`, `K_0 = 118`):** Exact $S_f(M_0) = 2,991,530 \implies t_f \ge \lceil m_f / S_f \rceil = \mathbf{528 > 118}$ (`4.47×` $\ell^1$ mass refutation!).
   - **All-Cusps Fixed `κ = 1/3` (`55,280` functionals = $\sum_{Q\mid N}\lfloor Q/3\rfloor$, `K_0 = 118`):** Because $f|W_Q = \pm f$, exact all-cusps $\ell^1$ mass is $S_f^{\mathrm{all}}(1/3) = \sum_{Q\mid N}\sum_{n\le \lfloor Q/3\rfloor} |a_n(f)| = \mathbf{1,064,133} \implies t_f^{\mathrm{all}} \ge \lceil m_f / 1,064,133\rceil = \mathbf{1,485 > 118}$ (`12.6×` $\ell^1$ mass refutation! Notice at fixed $\kappa$, $D_f^{\mathrm{all}} \le S_f^{\mathrm{all}} \ll_\varepsilon N^{3/2+\varepsilon}$, so $N^{2-o(1)}$ is IMPOSSIBLE at fixed $\kappa$!).
   - **One-Cusp Window 1 (`M_1 = ceil(53130^{4/3}) = 1,997,346`, `s(53130) = 16`):** Mass survival requires $S_f(M_1) \ge 98,703,360$ (open to test!).
3. **One-Cusp Real-Distance & Higher-Weight Rounding Bounds (Proved):**
   - For the full mixed complement at squarefree $N$ ($M \ge N$): $\|g\|_{\mathrm{Pet}} \ll_\varepsilon N^\varepsilon (N/M^{3/2})\sum_{n\le M}|a_n(g)|$, giving $D_f(M) \gg_\varepsilon N^{-\varepsilon}\min(M^{3/2}, M(M/N)^{5/4})$ — sharp $M^{3/2-o(1)}$ at $\beta = 2/3$ generally (prime $\beta = 1/2$), and **$N^{7/4-o(1)}$ at Window 1 ($M_1 = N^{4/3}$)**!
   - Higher-weight census ($k \ge 4$, 74 spaces) refuted any universal factor-2 rounding law: max exact rounding overhead **`542`** (minimizing response $533 r_M$).
4. **Cryptographic Two-Window Blind `H4` Pass (`N ∈ {210, 690, 330, 714}`, `s(N) = 2^{min{j: 8j^3 >= ceil(log_2 N)^2}}`):**
   - Mode 1 (Masked): **`24/24`** (`16/16` real + `8/8` decoys). Mode 2 (Unmasked): **`16/16` primitive ($|a\cdot u|/r_M = 1$)**.
   - Window 0 ($M_0 = \max(2B, 4D)$, $K^{(0)} = s(N)K_0$): $D_f/S_f \in [0.722, 0.843]$; at `N=714` `(289,6272,6561)` ($r_M = 3,840 > D_f \approx 3,005.2$), $\lceil r_M/D_f\rceil = 2$, $t_f, \kappa_f^{(1)} \in [2, 3] \ll 96$.
   - **Window 1 ($M_1 = \lceil N^{4/3}\rceil$, $K^{(1)} = s(N) \in \{4, 8\}$):** **$D_f/S_f \in [0.99208, 1.00000]$** (**exact $D_f = S_f = 120,903$** at `N=690`, `(23,2025,2048)`!), $t_f = \kappa_f^{(1)} = 1$ on `6/8` and $\le 2$ on `8/8`; weighted projection residual $R$ kept $\|R\|_\infty \in [2.097, 3.113]$ (certifying ~12–14% of $D_f$).
5. **Sol's Exact Zonotope Containment & Weighted Deficit LP:**
   Partition $\{1,\dots,M\} = I \sqcup J$ with $I = \{n : a_n(f) \ne 0\}$, $J = \{n : a_n(f) = 0\}$ (quantify $|J|$; do NOT assume positive asymptotic density!). By LP duality:
   $$D_f = S_f \iff -C_I\operatorname{sgn}(a_I) \in C_J[-1,1]^J \iff \left|\sum_{n\in I}\operatorname{sgn}(a_n(f))\, c_n\right| \le \sum_{n\in J}|c_n|\;\;\forall c \in V,$$
   and more generally the **exact weighted deficit LP** is:
   $$S_f - D_f = \min_{\substack{Cu=0\\ \|u\|_\infty \le 1}} \sum_{i \in I} |a_i|\big(1 - \operatorname{sgn}(a_i)u_i\big).$$
6. **Cusp Polar-Part Dictionary (`T1–T4, T7`), Prime Literal Frame (`T6, T8`), All-Cusps Tiling (`T9`) & One-Cusp $L^2$ Degeneration (`D-6`):**
   - **`T1`:** $u \in \Lambda_{\mathrm{full}}(M) \iff \sum u_n q^{-n}$ is the polar part of a function in $L(M\cdot\infty)$ on $X_0(N)$; pivots = Weierstrass gaps; non-pivots = numerical semigroup ($\ge$ gonality); $\mathbb Z^M/\Lambda_{\mathrm{full}}(M) \cong \mathbb T$ for $M \ge B$ (Sturm). Note: $\mathcal O(X_0(N)\setminus\infty)$ is a ring, **polar parts do NOT multiply autonomously** (regular Laurent tails enter products!), and weight-$k$ relations form a module over that same ring!
   - **`T3, T4, T7`:** Polar parts of eta quotients with poles only at $\infty$, **with dilations**, span $\Lambda_{\mathrm{full}} \otimes \mathbb Q$ at all nine $\omega(N)=3$ levels $< 120$ (open: **`R-1.1`** — distinguish spanning with vs without dilations!). $\det\Lambda_{\mathrm{full}}(M)^2 = \det(C C^t)$; at **prime** level $v^2 = |\operatorname{disc}\mathbb T|$ and $\log\det\Lambda_{\mathrm{full}}$ links to $h_{\mathrm{Pet}}(N)$ (note: the recalled Jorgenson–Kramer asymptotic $h_F(J_0(N)) \sim (g/3)\log N$ assumes $2, 3 \nmid N$, which FAILS at `53,130`!).
   - **`T6, T8` (Prime $N$, rational newform $f$, $M = \max(2B, 4D)$):** $c_0\|h\|^2 \le \sum_{n\le M} |a_n(h)|^2 e^{-2\sqrt 3\pi n/N}/(4\pi n) \le 3\|h\|^2$ ($c_0 \ge 0.298$), giving $D_f(2B) \ge (4\pi/3)^{1/2} c_0 \|f\|$ ($N^{1/2}$ beyond the earlier literal-window bound).
   - **`T9` & `D-6` (Squarefree $N$, $\kappa > 0.2389$):** In the weighted all-cusps norm (`n <= κ Q` at cusp of width $Q$, via $W_Q$), `T9` gives uniform constants $[1 - 3e^{-2\pi(\sqrt 3-1)\kappa}, 3]$ (`>= 0.352` at $\kappa = 1/3$, weighted all-cusps sine `>= 0.3427` independent of $N$!), whereas **`D-6`** proves the one-cusp weighted $L^2$ lower frame constant for $h = P_1 | W_p$ degenerates like $O(p/N)$ (`<= 0.0059` at `53,130`, `<= 0.085` at `2,534`). Note `D-6` is an $L^2$ degeneration, distinct from the $\ell^1$ mass refutation `528 > 118`!

---

## 2. Five-Subagent 4–6 Hour Deep Architecture

- **Subagent A — Real-Distance Breakthrough (`D_f` at Fixed $\kappa$ & Widened Window 1) + All-Cusps Zonotope / Weighted Deficit LP:**
  1. **Match the right asymptotic target to the right window:**
     - At **fixed $\kappa$** (e.g. $\kappa = 1/3$, or prime literal `2B`): attack **`D_f >> N^{3/2 - o(1)}`** (closing `R-D2` at prime `2B` and composite all-cusps!).
     - At **widened Window 1** — **BOTH One-Cusp $M_1 = \lceil N^{4/3}\rceil$ AND All-Cusps Window 1 ($\kappa \asymp N^{1/3}$, where $S_f^{\mathrm{all}}(\kappa) \asymp \kappa^{3/2} N^{3/2} \asymp N^2$ AND `T9` eliminates `D-6`'s $O(p/N)$ degeneration!)**: attack pushing proved **$D_f$ strictly above $N^{7/4}$ toward $N^{2 - o(1)}$**!
  2. **All-Cusps Zonotope Containment & Exact Weighted Deficit LP:** Formulate both Sol's zonotope criterion and the weighted deficit LP $S_f - D_f = \min_{Cu=0,|u|\le 1} \sum_{i\in I}|a_i|(1 - \operatorname{sgn}(a_i)u_i)$ in both one-cusp and all-cusps windows (where $a_n(f|W_Q) = w_Q(f) a_n(f)$ replicates zeros across cusps!). Quantify $|J|$ rigorously (no unproven positive-density assumption!) and determine whether approximate zonotope containment beats $\ell^2/\ell^\infty$ projection!

- **Subagent B — Weight-2 Covering Radius (`R-2.1`: $\operatorname{covrad}_\infty(\Lambda_{\mathrm{full}})$) Beyond Banaszczyk:**
  1. **NOTE CRITICAL TRAP:** Banaszczyk transference CANNOT give `R-2.1` directly because $\Lambda_0^*$ is the projection of $\mathbb Z^M$, so $\lambda_1(\Lambda_0^*) \le 1$ and the generic transference bound is $\ge \operatorname{rank}/2$!
  2. Attack **`R-2.1`** via **actual modular-curve / integral-basis geometry**:
     - Test **Riemann–Roch / Arakelov integral bases** on $H^0(X_0(N), \mathcal O(\sum_{Q\mid N} \lfloor \kappa Q \rfloor Q))$ (note that when total divisor degree $> 2g - 1$, Weierstrass gaps vanish completely, yielding unitriangular echelon bases without dual Hecke eigenvalues!).
     - Test precisely WHY weight-2 H4 stayed `t_f <= 2` while weight 16 hit rounding overhead `542`: is it purely codimension ratio $D/M$, weight-2 arithmetic geometry, or can you construct an explicit **weight-2 high-overhead counterexample** where $\kappa_f^{(1)} - r_M/D_f$ grows unboundedly (separating $t_f$ from $\kappa_f^{(1)}$ in weight 2)?

- **Subagent C — Oldform All-Cusps Operator Algebra (`R-9.1`), Dimension Obstruction, Eta Spanning (`R-1.1`) & Minimal Viable Tradeoff at `N = 53,130`:**
  1. **Test the Operator-Dimension Obstruction & Exact Operator Order First!** When $\gcd(n, Q) > 1$, $U_p$ and $W_Q$ do NOT commute: the functional $h \mapsto a_n(h | W_Q) = a_1(h | W_Q T_n)$ pairs with **$W_Q T_n$, NOT $T_n W_Q$**! Moreover, under the oldspace matrix decomposition, $\dim_{\mathbb Q} \mathbb Q[T_n, W_Q] = \sum_{d \mid N} 4^{\omega(N/d)} g_{\mathrm{new}}(d)$ equals **`71,369 > 55,280`** at `N = 53,130` (already **`2,475 > 2,296`** at `2,310`!). Prove or refute this matrix decomposition — cleanly separating **additive spanning of the full operator order** (impossible if $71,369 > 55,280$!) from **algebra generation**, **polar-part spanning**, and **targeted $q e_f$** (with explicit proof of $m_f \mid q$ in $\operatorname{End}(J_0(N))$ with oldforms!).
  2. **Eta-Quotient Spanning (`R-1.1`):** Explicitly distinguish spanning **with dilations** vs **without dilations** for $\omega(N) \ge 3$, and check whether the all-cusps window (where *every* eta quotient contributes) lowers spanning heights dramatically!
  3. **Minimal Viable Widening/Cap Tradeoff at `N = 53,130`:** Given `528 > 118` (one-cusp `M_0`) and `1,485 > 118` (all-cusps `κ = 1/3`), compute the exact viable $(\kappa, K)$ and Window-1 $(M_1 = 1,997,346, s(53130)=16)$ mass thresholds (testing exact $S_f(M_1)$ vs $98,703,360$ via fast Euler-product sieve if feasible in Python, or deriving exact verified bounds!).

- **Subagent D — Independent Exact Python/SymPy Crucible:**
  Independently verify in exact Python/SymPy (with `--selftest` and adversarial controls, Euler-tail decoy, chain decoy): exact weighted deficit LP on weight-2 spaces, oldspace $W_Q T_n$ vs $T_n W_Q$ & $\dim\mathbb Q[T_n, W_Q]$ (`2,310`, `53,130`), Riemann–Roch gap vanishing on $X_0(N)$, eta-quotient spanning with/without dilations, and exact `53,130` mass tradeoffs.

- **Subagent E — Hard Anti-Circularity Gate (`OBL-Z5-AXD`) & `H/S/M/R/P` Record Compiler:**
  Enforce the mandatory **`Implies m_f <= ___ with no bound on m_f assumed: YES/NO`** ruling on EVERY Part I theorem! Answer the deepest foundational question: *Can ANY modular-curve geometry (`X_0(N)` Weierstrass gaps, Arakelov/Faltings height $h_F(J_0(N))$, eta quotients, zonotopes) yield a genuinely NON-CIRCULAR upper bound on $m_f$ — or is every targeted short-frame statement strictly circular with $m_f$ unless paired with an external global bound?* Gate List B vs List A and maintain `=== CONTINUATION_STATE ===`.

---

## 3. Mandatory Output Structure

Begin your final response with the exact line `=== W20-BIG4-6PRO BEGIN ===` and end with the exact line `=== W20-BIG4-6PRO END ===`.

1. **PART I — Executive Verdict (incl. mandatory `YES/NO` anti-circularity verdict on every theorem) & Unconditional `=== CONTINUATION_STATE ===` Block** (exact schema: `RUN`, `CLAIM REGISTER` with `PROVED-FULL|SKETCH|EXACT-COMPUTED|NUMERIC|HEURISTIC|REFUTED|UNTOUCHED`, `A–E` atomic next steps + kill criteria, `DO-NOT-REDO LIST`, `NEGATIVE REGISTER`, `COMPUTATION`, `TURN 2 PRIORITY`, `GATE C`).
2. **PART I (continued) — Self-Contained Proofs, Archive Bindings & Strict List B vs List A.**
3. **PART II — Public Mathematical Research Record (`H / S / M / R / P` across A–E, Top 10 Ranked Leads, Complete Inline Reproducible Python Verification Code).**
