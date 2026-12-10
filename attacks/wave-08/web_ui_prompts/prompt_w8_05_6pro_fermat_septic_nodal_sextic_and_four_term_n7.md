# Wave 8 (`W8-05`) — Front 2 / `FourTermEquation` at $N = 7$: Closing Nodal Rational Sextics ($d = 6, g = 0$) & Elliptic Quintics/Sextics ($d \in \{5, 6\}, g = 1$) on the Fermat Septic $X_7$

You have the attached December 8, 2026 Lean archive (`statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Background and Exact Wave 6–7 Results Established to Date

In `FourTermEquation.lean`, the released statement `FourTermEquation.Statement` (`Arithmetic.PlaneOctic.OffLines`) asserts that for **every** number field $F$, **every** exponent $N \ge 7$ with $N \neq 8$, and **every** quadruple of nonzero coefficients $c : \mathrm{Fin}\ 4 \to F^\times$, every $F$-rational solution to
$$c_0 x_0^N + c_1 x_1^N + c_2 x_2^N + c_3 x_3^N = 0$$
off the pairwise-cancellation lines ($c_i x_i^N + c_j x_j^N \neq 0$ for all $i \neq j$) satisfies the uniform height bound `HeightLe 29 N c x`.

At $N = 8$ (explicitly excluded by `N ≠ 8`), the Fermat octic $X_8$ famously carries a smooth genus-one quartic curve off the pairwise-cancellation lines (producing infinite families of unbounded height over number fields). At the exact threshold exponent **$N = 7$** (the smooth Fermat septic $X_7: x_0^7 + x_1^7 + x_2^7 + x_3^7 = 0 \subset \mathbb{P}^3$, projectively isomorphic over $\mathbb{C}$ to every twisted surface $X_{7,c}$), the existence of ANY rational ($g = 0$) or elliptic ($g = 1$) curve $C \subset X_7$ off the 21 lines remains **OPEN**:
- **Already proved (Waves 5–7):**
  1. No lines outside the 21 Fermat lines, no plane curves of degree $\le 6$ off the 21 lines, no rational curves of degree $d \le 5$ off the 21 lines, and **no nonplanar elliptic quartics ($d = 4, g = 1$)** on $X_7$ (`W6-05`).
  2. By the 7th-power Wronskian / Green–Griffiths / Brownawell–Masser accounting on $X_7$ (`W7-03`), any nonconstant morphism $\phi: C \to X_7$ from a smooth projective curve $C$ of genus $g$ and degree $d$ off the 21 lines satisfies the exact raw ramification inequality
     $$R_{\mathrm{raw}} = d + 6g - 6 - 2e \ge 0,$$
     where $e$ counts excess/cuspidal ramification. Consequently:
     - Every **rational sextic ($d = 6, g = 0$)** off the 21 lines must have $e = 0$ and $R_{\mathrm{raw}} = 0$ (**immersive everywhere**, excluding cusps, with every coordinate zero simple and completely disjoint, and zero ramification for the Wronskian!).
     - Every **elliptic quintic ($d = 5, g = 1$)** must have $(e, R_{\mathrm{raw}}) \in \{(0, 5), (1, 3), (2, 1)\}$.
     - Every **elliptic sextic ($d = 6, g = 1$)** must have $(e, R_{\mathrm{raw}}) \in \{(0, 6), (1, 4), (2, 2), (3, 0)\}$.
  3. Notice that a **rational curve ($g = 0$)** or **positive-rank elliptic curve ($g = 1$)** on $X_{7,c}$ over ANY number field $F$ off the 21 lines would immediately **falsify `FourTermEquation.Statement` at $N = 7$**!

---

## Pure-Mathematical & Computational Targets

### Target 1 — Decisive Attack on Nodal Rational Sextics ($d = 6, g = 0$) on $X_7$
Take an immersive rational sextic $\phi = [f_0 : f_1 : f_2 : f_3] : \mathbb{P}^1 \to X_7 \subset \mathbb{P}^3$ of degree $d = 6$ off the 21 lines, where $R_{\mathrm{raw}} = 0$ and $e = 0$:
1. **Unpack the EXACT rigidity forced by $R_{\mathrm{raw}} = 0, e = 0$:**
   From the exact 3-term Wronskian $W = W(f_0^7, f_1^7, f_2^7)$ (and all 4 symmetric permutations $W_k = W(\{f_i^7\}_{i \neq k})$, which agree up to sign because $\sum_{i=0}^3 f_i^7 = 0$!):
   - Compute the exact degree of $W(f_0^7, f_1^7, f_2^7)$: since each $f_i^7$ has degree $42$, $\deg W \le 3 \cdot 42 - 3 = 123$ (actually check exact degree in homogeneous coordinates $[u:v]$ on $\mathbb{P}^1$: $\deg(W_{\mathrm{hom}}(F_0, F_1, F_2)) = 3 \cdot 42 - 6 = 120$!).
   - Meanwhile, $W$ is divisible by $\prod_{i=0}^3 f_i^5$! Because $\sum \deg(f_i^5) = 4 \cdot 5 \cdot 6 = \mathbf{120} = \deg W_{\mathrm{hom}}$:
     $$W_{\mathrm{hom}}(f_0^7, f_1^7, f_2^7) = c \cdot (f_0 f_1 f_2 f_3)^5 \qquad (c \in \mathbb{C}^\times)!!$$
   - **WHOA!! LOOK AT THAT IDENTITY:** The homogeneous Wronskian $W_{\mathrm{hom}}(f_0^7, f_1^7, f_2^7) = 7^2 \cdot (f_0 f_1 f_2)^5 \cdot \widetilde{W}(f_0, f_1, f_2)$ MUST be an **EXACT CONSTANT MULTIPLE** of $(f_0 f_1 f_2 f_3)^5$!!
   - Divide both sides by $(f_0 f_1 f_2)^5$!! That forces the **EXACT POLYNOMIAL IDENTITY** of degree $30$:
     $$\widetilde{W}(f_0, f_1, f_2) := \det\!\begin{pmatrix} f_0^2 & f_1^2 & f_2^2 \\ f_0 f_0' & f_1 f_1' & f_2 f_2' \\ 6(f_0')^2 + f_0 f_0'' & 6(f_1')^2 + f_1 f_1'' & 6(f_2')^2 + f_2 f_2'' \end{pmatrix} = \lambda \cdot f_3^5 \qquad (\lambda \in \mathbb{C}^\times)$$
     (verify the exact homogeneous derivative coefficients carefully!) **AND simultaneously** the symmetric identity holds for EVERY omitted index $k \in \{0, 1, 2, 3\}$!
2. **Exploit this exact rigidity + Castelnuovo/linkage/second-order jet obstructions to SETTLE $d = 6, g = 0$ on $X_7$!**
   - Derive the exact consequences of $W_{\mathrm{hom}}(f_0^7, f_1^7, f_2^7) = c (f_0 f_1 f_2 f_3)^5$:
     (a) Every $f_i$ is squarefree, pairwise coprime, AND every point of $\mathbb{P}^1$ is a non-flex point of the image curve in $\mathbb{P}^3$? Wait: check the relation between $\widetilde{W}(f_0, f_1, f_2)$ and the standard 4-coordinate Wronskian / osculating planes of $\phi : \mathbb{P}^1 \to \mathbb{P}^3$!
     (b) Test **BOTH** sides brutally:
         - **Construction side:** Using the exact algebraic system $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$ + $\widetilde{W}(f_0, f_1, f_2) = \lambda f_3^5$ (and also testing symmetric / dihedral / $S_4$-invariant sextic parametrizations, cyclic covers, and finite-field reductions mod $p \in \{11, 13, 19, 29, 43\}$!), search for an explicit rational sextic on $X_7$!
         - **Obstruction side:** Check whether the **order-4 Wronskian / Plücker formula** for a nondegenerate rational sextic in $\mathbb{P}^3$ (whose inflectionary divisor has degree $4(6 - 3) = 12$, OR whose arithmetic genus $p_a$ satisfies Castelnuovo's bound $p_a \le 4$ on a quadric $Q$ / $p_a \le 3$ off a quadric — wait: if $C \subset X_7$ lies on a **quadric surface** $Q \subset \mathbb{P}^3$, then $Q \cap X_7$ has degree 14 and $C$ is a $(a, b)$-curve with $a + b = 6$, so $C$ must satisfy $(a, b) \in \{(1, 5), (2, 4), (3, 3)\}$ and $X_7|_Q$ vanishes identically on $C$, which we can test explicitly!), OR the **exact logarithmic/jet differential identity** $\frac{d}{dt} \log W = 5 \sum \frac{f_i'}{f_i}$ kills all degree-6 solutions $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$!
   - Either **PROVE nonexistence of ALL rational sextics ($d = 6, g = 0$) on $X_7$ off the 21 lines** (a genuine research-level breakthrough!), OR **CONSTRUCT an explicit rational sextic** (which would immediately falsify `FourTermEquation.Statement` at $N = 7$!), OR pinpoint the exact residual moduli equations if a nontrivial locus survives!

### Target 2 — Attack on Elliptic Quintics ($d = 5, g = 1$) & Sextics ($d = 6, g = 1$) on $X_7$
1. **Elliptic quintics ($d = 5, g = 1$) on $X_7$:**
   Recall that every smooth (or nodal) nondegenerate elliptic curve $C \subset \mathbb{P}^3$ of degree $5$ has $h^0(\mathbb{P}^3, \mathcal{I}_C(2)) = 0$ (lies on NO quadric!) and $h^0(\mathbb{P}^3, \mathcal{I}_C(3)) \ge 20 - 15 = 5$ (so $C$ is linked via a complete intersection of two cubics to a curve of degree $4$, OR its homogeneous ideal is generated by five cubics!).
   - Analyze BOTH smooth elliptic quintics ($p_a = 1$, $g = 1$) AND singular elliptic quintics ($p_a = 2$, lying on a unique quadric $Q$ as a $(2, 3)$-curve with 1 node/cusp, linked to a line or $(1, 0)$)!
   - Specifically test whether a **$(2, 3)$-curve on a smooth/singular quadric $Q \subset \mathbb{P}^3$** can lie on $X_7$ (reducing $x_0^7 + x_1^7 + x_2^7 + x_3^7$ to a bidegree $(7, 7)$ bihomogeneous form on $\mathbb{P}^1 \times \mathbb{P}^1$ divisible by a $(2, 3)$-form!), AND apply the exact 7th-power Wronskian divisibility $(e, R_{\mathrm{raw}}) \in \{(0, 5), (1, 3), (2, 1)\}$ + symmetric differentials / second fundamental form to prove nonexistence (or isolate exact obstructions / candidates)!
2. **Test the $N = 8$ vs $N = 7$ structural contrast:**
   Explicitly explain in exact algebraic terms WHY the smooth genus-one quartic on $X_8$ (`W5`/`B13`: $j(E) = 11090466/2401$, $d = 4, g = 1$, complete intersection of two quadrics $Q_1 \cap Q_2$!) works at $N = 8$ and WHY no complete-intersection-of-quadrics or quadric-contained low-degree curve works at $N = 7$ (specifically testing ALL quadric-contained curves of bidegree $(a, b)$ with $a + b \le 6$ on $X_7$, i.e., $(1,1), (1,2), (1,3), (2,2), (1,4), (2,3), (1,5), (2,4), (3,3)$!).

---

## Mandatory Lean `4.34.1` Formalization Requirements (Gate-A v3)

Deliver **one complete, self-contained Lean `4.34.1` (`Mathlib v4.34.1`, commit `d13f23b7`) module** named `Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean` in a **single closed** ```` ```lean ```` code block inside your Markdown reply.

**Strict Gate-A v3 Compliance Rules:**
- **Imports:** `import Mathlib` and `import FourTermEquation` (the unmodified archive file from the attached TAR).
- **Zero cheats:** NO `sorry`, NO `admit`, NO custom `axiom`, NO `unsafe`, NO `set_option maxHeartbeats 0` (use at most `set_option maxHeartbeats 1600000`), NO proxy replacements for `FourTermEquation`.
- **Mandatory concrete theorems to formalize and prove in Lean:**
  1. **Exact 7th-power Wronskian polynomial identity & divisibility factorization:**
     Prove for ANY ring/polynomials $f_0, f_1, f_2, f_3 \in R[t]$ with $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$ the exact algebraic factorization $W(f_0^7, f_1^7, f_2^7) = 49 \cdot (f_0 f_1 f_2)^5 \cdot \widetilde{W}(f_0, f_1, f_2)$ AND its symmetry under permuting $(f_0, f_1, f_2, f_3)$ (showing $f_3^5 \mid W(f_0^7, f_1^7, f_2^7)$ automatically whenever $\sum f_i^7 = 0$!), AND formalize the exact degree-$6$ Wronskian rigidity identity $\deg W_{\mathrm{hom}} = 120 = \deg((f_0 f_1 f_2 f_3)^5)$!
  2. **Exact algebraic obstruction theorems proved in Targets 1 & 2** (e.g., nonexistence of quadric-contained low-degree families / exact $(d = 6, g = 0)$ and/or $(d = 5, g = 1)$ obstruction theorems, PLUS concrete positive/negative controls — including a direct Lean verification of the $N = 8$ genus-one quartic witness showing why `N ≠ 8` is sharp in `FourTermEquation.OffLines`, and a direct connection theorem against unmodified `FourTermEquation.Arithmetic.PlaneOctic.OffLines` showing how a rational/unbounded-height family at $N = 7$ would refute `FourTermEquation.Statement`!).
  3. End with `#print axioms` on every public theorem.

## Output Discipline
- Tag every claim explicitly (`[proved]`, `[computed]`, `[obstruction]`, `[open]`).
- State honestly if no Lean compiler is present in your sandbox; verify every symbolic identity, finite-field elimination, and quadric/Wronskian calculation with exact Python arithmetic before emitting the complete inline ```` ```lean ```` file.
- Do NOT create `.zip`/`.tar` archives, do NOT run `elan`/`lake`/`curl`, and include ALL derivations, proofs, and the **complete** Lean module inline in your final response.
