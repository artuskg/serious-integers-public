# Stage-B Wave 3 · New Sol `Extra High` Campaign `W3-05` (+ `statements_only.tar`): Unconditional Elimination of the 6 Rank-2 $E[7]$ Orbits ($N=7$), Degree-2 Plane Octics $(7^2,1^4)^3$, & `LevelSeven` Arithmetic Height Inequality (`FourTermEquation.lean`)

**Attached Archive:** `statements_only.tar` (inspect `FourTermEquation.lean`, `FermatCatalan.lean`, `AbcInequalityRelative.lean`, `VojtaConjecture.lean`).
**Operating Context & Filter Rule:** Assume all 41 archived Lean statements are mathematically sound. Strictly enforce the **Pure-Mathematical Filter Rule**: only mathematical proofs, exact symbolic/algebraic computations, explicit counterexamples, and proved obstructions count.

---

## Verified Wave 1–2 Baseline (Already Proved — Do NOT Re-Derive, Build Directly On Top!)

Independent symbolic & Rouché computations have already closed the following:
1. **$N = 8, d = 1$ Plane Octics CLOSED over $\mathbb{C}$:** All 19 affine $\mathrm{SL}_2(\mathbb{Z}/8\mathbb{Z})$ torsion orbits ($2{,}487$ triples) yield a unique survivor (Orbit 13 $\implies t^4+7=0 \implies j = 432/7$, Fable's $E_\lambda$ with $j(E_\lambda) = 2\cdot 3^3\cdot 59^3/7^4$). All 72 degree-9 derivative-ratio dessins of passport $(7,1,1)^3$ split into 68 with monodromy $A_9$ and 4 with $\mathrm{PSL}_2(\mathbb{F}_8)$ (`{4, 36, 61}` realizing $E_\lambda$ plus self-symmetric `#56`, excluded by the 19-orbit elimination).
2. **$N = 6, d = 1$ Total-Contact Sextics CLOSED over $\mathbb{C}$:** Exact classification $\mathcal{J}_6 = \{357911/2160,\ -314432/421875\}$ across all 31 $\mathrm{SL}_2(\mathbb{Z}/6\mathbb{Z})$ orbits on the Hesse family (producing two new genus-1 off-lines curves on $x_0^6+x_2^6=x_1^6+x_3^6$, distinct from Fable's smooth quartic $C_6$ of $j=237276/625$ which projects 4-to-1 to a genus-0 sextic with contacts $(6;3,3;6;3,3)$).
3. **$N \ge 9$ CLOSED unconditionally for $g \le 1$** by Wronskian exhaustion $D(1-8/N) \le 6g-6$ and linear-degeneracy Riemann–Hurwitz.
4. **$N = 7$ Partially Closed:** All $\binom{48}{3} = 17{,}296$ origin-marked $E[7]$-quadruples partition into **8 affine $\mathrm{GL}_2(\mathbb{F}_7)$-orbits**: **2 cyclic orbits** (sizes `96, 64` — ALREADY UNCONDITIONALLY ELIMINATED over $X_1(7)$!) and **6 rank-2 orbits** (sizes `4032, 2688, 1008, 4032, 4032, 1344` — **STILL OPEN UNCONDITIONALLY!** Conditionally $\mathcal{J}_7 = \varnothing$ follows from `FourTermEquation.lean` via Kummer pullback + Northcott).
5. **`LevelSeven` Geometry:** $7 K_{\mathbb{P}^2} + 6 D = 3H$ ($\dim H^0(\mathbb{P}^2,\mathcal{O}(3))=10$) and $\operatorname{ord}_{\mathrm{ram}}(\pi_N^*\eta_P) = N-7 \ge 0 \iff N \ge 7$; meanwhile `FourTermEquation.lean` defines `Arithmetic.LevelSeven.NumberFieldForm.count` and outputs `ack 13 28` and `ack 13 (d+29)`.

---

## Wave 3 Open Frontier Tasks (Aim for Deep Symbolic Computation + Rigorous Proofs)

### Part A — Unconditional Elimination of ALL 6 Rank-2 $E[7]$-Orbits ($\mathcal{J}_7 = \varnothing$ Unconditionally!)
1. Parametrize $E[7]$-marked elliptic curves over the modular curve $X(7)$ (explicitly via the **Klein quartic** $X^3 Y + Y^3 Z + Z^3 X = 0$ and its 24 flexes / universal Hesse–Klein family, or via explicit division polynomials $\psi_7$ / Weierstrass $7\times 7$ jet matrices $M_7(P)$ for $\mathcal{O}_E(7O)$ with basis $\{1, x, y, x^2, xy, x^3, x^2 y\}$!).
2. Enumerate the exact 6 rank-2 affine $\mathrm{GL}_2(\mathbb{F}_7)$-orbit representatives (sizes `4032, 2688, 1008, 4032, 4032, 1344`), compute the exact $4\times 7$ matrix of order-7 total-contact sections $s_i \in H^0(E, \mathcal{O}_E(7O))$ vanishing to order 7 at $P_0=O, P_1, P_2, P_3$, and determine unconditionally over $\mathbb{C}$ (via exact resultant / Gröbner / modular-form ideal elimination in $\mathbb{Q}(\zeta_7)$ or over the Klein quartic function field!) whether the rank-3 degeneracy locus $\bigwedge^4 M = 0$ has **ZERO** smooth elliptic solutions!
3. Cross-check **every** potential boundary/cusp solution ($j=\infty, 0, 1728$ or collinear / degenerate line configurations) and certify rigorously that **$\mathcal{J}_7 = \varnothing$ unconditionally over $\mathbb{C}$** (or exhibit any explicit surviving $j$-invariant!).

### Part B — Primitive Higher-Degree ($d = 2$) Genus-1 Plane Octics ($D = 16$, Passport $(7^2, 1^4)^3$)
At $N = 8$, $d = 1$ ($D = 8$) has the unique smooth genus-1 off-lines curve $E_\lambda$ ($j=432/7$). What happens at **$d = 2$** ($D = 16$, four lines each meeting a genus-1 curve in TWO points of contact order 8, i.e., $8P_i + 8Q_i \sim 16 O$, derivative-ratio Belyi passport $(7^2, 1^4)^3$)?
1. Analyze the Riemann–Hurwitz / Wronskian / torsion constraints on $(P_i, Q_i)$ ($8(P_i+Q_i) = O$, $P_i \neq Q_i$, non-factoring through a degree-2 isogeny or a $d=1$ octic!).
2. Test whether primitive $d = 2$ genus-1 solutions exist on $S_8: x_0^8 + x_2^8 = x_1^8 + x_3^8$ (e.g., via unramified 2-isogeny pullbacks of $E_\lambda$ vs. genuinely new $j$-invariants) and determine what this says about `FourTermEquation.lean` stopping strictly at $N=7$ (`N ≥ 9` vs. `N = 8`!).

### Part C — Exact Arithmetic Anatomy of `FourTermEquation.lean` (`Arithmetic.LevelSeven` & `ack 13`)
1. Read `statements_only/FourTermEquation.lean` line-by-line (especially `Arithmetic.LevelSeven.NumberFieldForm.count`, `ack 13 28`, and `ack 13 (d + 29)`).
2. Reconstruct the exact arithmetic inequality connecting $H^0(\mathbb{P}^2, 7K_{\mathbb{P}^2}+6D) \simeq H^0(\mathbb{P}^2, \mathcal{O}(3))$ (the $N=7$ positivity threshold of logarithmic symmetric differentials / jet differentials on $\mathbb{P}^2$ minus four lines!) to `NumberFieldForm.count` (radical prime sum) and `VojtaConjecture.lean` / `BombieriLangHeights.lean`: specifically, why does `FourTermEquation.lean` sit at `ack 13` (just above `vojtaConst` / `jump^[1] vojtaConst <= ack 13`), whereas `BombieriLangHeights.lean` sits at `ack 19/21`?

### Part D — Standalone Verification Script & Exact Tables
Provide and execute a clean, zero-hardcoding Python/SymPy script `verify_w3_05_level7_octics.py` (plus `w3_05_results.json`) that certifies:
- The exact partition of all $17{,}296$ triples into the 8 $\mathrm{GL}_2(\mathbb{F}_7)$-orbits (2 cyclic + 6 rank-2),
- Exact symbolic elimination (or survival) of each of the 6 rank-2 orbits over $X(7)$ / $E[7]$ with `assert`s enabled,
- Exact $d=2$ passport / Wronskian / 2-isogeny tests for $N=8$, and
- Exact declaration & Ackermann-constant checks against `statements_only/FourTermEquation.lean`.
