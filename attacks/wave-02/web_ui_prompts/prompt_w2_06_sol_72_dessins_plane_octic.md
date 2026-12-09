# Stage-B Wave 2 — Sol `xhigh` Campaign 06: Complete Exact Classification of All 72 Candidate Plane Octic Dessins & `FourTermEquation.lean` (`N != 8`, `LevelSeven`)

**Premise (fixed):** Assume Levent Alpöge & colleague's attached 41 Lean 4 statement files (`statements_only.tar`) are mathematically sound. Pure-Mathematical Filter Rule applies.

---

## 1. Wave 1 Proven Launchpad (`B13` — Exact SymPy Certified!)

1. **`FourTermEquation.lean` (`N >= 7`, `N != 8`, `ack 13`):**
   - Fable discovered an explicit smooth genus-1 quartic curve $E_\lambda \subset \mathbb{P}^3$ ($\lambda^4 = 2$):
     $$x_0^2 + x_2^2 + \lambda x_1 x_3 = 0, \qquad x_1^2 + x_3^2 + \lambda x_0 x_2 = 0,$$
     which lies identically on the Fermat-like octic surface $x_0^8 + x_2^8 = x_1^8 + x_3^8$, refuting Ng–Yeung (2016) and Li–Yi–Korhonen (2024) on Hayman's $f^8 + g^8 + h^8 = 1$!
   - Exact invariants (SymPy-certified in `wiki/tools/check_elliptic_quartics.py`):
     - $j(E_\lambda) = 11{,}090{,}466 / 2401 = 2\cdot 3^3\cdot 17^3\cdot 23^3 / 7^4$ (wait: verify exact prime factorization!);
     - Intermediate quotient has $j = 740{,}772 / 49$;
     - Under $y_i = x_i^8$, the image in $\mathbb{P}^2$ ($y_0 + y_2 = y_1 + y_3$) is a **plane octic of geometric genus $1$ with four smooth contacts of order $8$** with the four coordinate lines $y_i = 0$;
     - Its normalization $C$ has exact $j$-invariant **$j(C) = 432 / 7$** (note $432 = 2^4 \cdot 3^3$), and the four contact marks form a cyclic order-4 torsion orbit!
   - Analogous explicit curves kill $N = 6$ (smooth genus-1 quartic) and $N = 5$ (conic), proving that `FourTermEquation.lean`'s range $N \ge 7, N \neq 8$ is **100% sharp**!
2. **The 72 Candidate Dessins (Wave 1 Wiki Attack #7):**
   - Consider genus-1 covers $f : C \to \mathbb{P}^1$ of degree $8$ branched over $\{0, 1, \infty\}$ (or 4-point covers arising from a genus-1 curve $C$ mapping to $\mathbb{P}^2$ of degree $8$ with four 8-fold tangent lines $y_0, y_1, y_2, y_3$ satisfying $y_0 + y_2 = y_1 + y_3$!).
   - In Wave 1, our wiki architect independently reproduced **72 candidate labeled dessins** (permutation triples / quadruples for degree-8 genus-1 maps with four total ramification / 8-fold contact points), **BUT matching Fable's $j = 432/7$ curve to its exact dessin(s) and classifying ALL 71 remaining dessins remained OPEN!**

---

## 2. Your 4-Part Exact Classification Mission

### Part A — Complete Exact Enumeration & Matching of All 72 Candidate Dessins
1. Write a clean, exact Python/SymPy script (`classify_72_plane_octics.py`) that:
   - Enumerates ALL isomorphism classes of degree-8 genus-1 branched covers / permutation models corresponding to a plane octic $C \to \mathbb{P}^2$ with four 8-fold contact lines $L_0, L_1, L_2, L_3$ in general position (or with $y_0 + y_2 = y_1 + y_3$): carefully explain the exact ramification/monodromy condition that gives the count **72** (and also check whether ANY other ramification profiles for genus $0$ or genus $1$ plane curves of degree $N \ge 7$ with four $N$-fold contact lines exist!).
   - **Identifies the EXACT labeled dessin(s) among the 72 that realize Fable's $j = 432/7$ octic**, computing its exact monodromy permutations $(\sigma_0, \sigma_1, \sigma_\infty)$ (or 4-point monodromy), its exact Belyi / rational function on the elliptic curve $C$, and verifying $j(C) = 432/7$ and the cyclic order-4 torsion orbit directly from the dessin!

### Part B — Exhaustive Survival Test of the Remaining 71 Dessins (Are There ANY Other $N = 8$ Curves?!)
1. For EVERY single one of the remaining 71 candidate dessins / monodromy orbits:
   - Determine its exact moduli dimension (rigid / 0-dimensional vs. positive-dimensional family!), its exact elliptic curve $j$-invariant(s) (algebraic over $\mathbb{Q}$!), and **test whether it actually embeds as a plane octic with four 8-fold tangent lines** (i.e., whether there exist four sections $y_0, y_1, y_2, y_3 \in H^0(C, \mathcal{O}_C(8P_0))$ with $\operatorname{div}(y_i) = 8 P_i$ satisfying a linear relation $y_0 + y_2 = y_1 + y_3$ — note that for an elliptic curve $C$, $8(P_i - P_0) \sim 0 \iff P_i - P_0 \in C[8]$ is an **8-torsion point**!!).
   - **HUGE INSIGHT — USE THIS!!** On ANY genus-1 curve $C$, four 8-fold contact lines $L_0, L_1, L_2, L_3$ on a degree-8 map $C \to \mathbb{P}^2$ correspond to **four 8-torsion points** $P_0 = O, P_1, P_2, P_3 \in C[8]$ such that the four functions $y_i$ with $\operatorname{div}(y_i) = 8 P_i - 8 O$ are **linearly dependent** (span a 3-dimensional subspace of $H^0(C, 8O)$ instead of 4-dimensional)!
   - Compute the **EXACT determinant / resultant locus on the modular curve $X(8)$ (or $X_1(8)$ / $X_0(8)$)** where four $8$-torsion divisors $8P_0, 8P_1, 8P_2, 8P_3$ admit a linear relation $c_0 y_0 + c_1 y_1 + c_2 y_2 + c_3 y_3 = 0$ with all $c_i \neq 0$!
   - **Settle once and for all:** Up to $\mathrm{PGL}_3(\mathbb{C})$ and permutation of lines, is Fable's $j = 432/7$ octic the **UNIQUE** genus-1 plane octic with four 8-fold tangent lines (or how many exact isomorphism classes exist, and what are ALL their $j$-invariants)?!

### Part C — Sharp Proof for ALL $N \ge 7, N \neq 8$ (Why $N = 7$ and $N \ge 9$ Have NO Genus-0 or Genus-1 Solutions, and How `LevelSeven` Works!)
1. Apply the exact same **torsion-linear-dependence / Wronskian / Nevanlinna–Cartan / Green–Brody** analysis to **general $N \ge 7$**:
   - Check $N = 7$: on an elliptic curve $C$, four 7-torsion points $P_0, P_1, P_2, P_3 \in C[7]$ — compute explicitly whether ANY linear relation $\sum c_i y_i = 0$ ($\operatorname{div}(y_i) = 7 P_i - 7 O$, $c_i \neq 0$) exists on $X(7)$! (And check $N = 9, 10, 11, 12$ and genus $0$ for all $N \ge 6$!)
   - **Explain the exact role of `Arithmetic.PlaneOctic` and `LevelSeven` in `FourTermEquation.lean`:**
     - Why is `N = 8` excluded in `FourTermEquation.lean` while `N = 7` and `N >= 9` are included?
     - Verify Fable's prediction: does `LevelSeven` mean sections of level $7$ (cubics $\times$ $(\text{log 2-form})^7$, pole order $6$, giving an $N$-independent exceptional locus on $\mathbb{P}^2$ consisting of lines + curves of degree $\le 8$), followed by an explicit classification showing that ONLY $N = 8$ admits a genus-1 curve with four $N$-fold tangent lines (whereas $N = 7$ and $N \ge 9$ have NO genus-0 or genus-1 solutions on the level-7 exceptional locus)?!
     - Reconstruct the exact geometry & algebra of the `LevelSeven` inequality and check the `ack 13` constant in `FourTermEquation.lean`!

### Part D — Deliverable Verification Script
Deliver `classify_72_plane_octics.py` (runnable Python/SymPy, zero unverified assertions!) outputting:
1. Exact classification of all 72 dessins + identification of $j = 432/7$;
2. Exact torsion-dependence determinant equations on $E[N]$ for $N = 6, 7, 8, 9$ (proving the exact set of $j$-invariants for $N = 6, 7, 8$!);
3. Verification of the `FourTermEquation.lean` sharpness ($N = 5, 6, 8$ counterexamples vs. $N = 7, \ge 9$ nonexistence of genus $\le 1$ curves).
