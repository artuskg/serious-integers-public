# Stage-B Self-Contained Prompt 08 (Attacks #7 & #8): Complete Classification of Degree-1 Elliptic Plane Octics ($E_\lambda$, $j = 432/7$) & CM Torsion Strength Test

**Premise:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` are mathematically sound. We are in **Stage B (active building and proving)**.

## Part I — Complete Classification of $N = 8$ Degree-1 Elliptic Plane Octics (Attack #7)
**Verified Breakthrough Already Proved:**
Let $\lambda^4 = 2$. The smooth genus-1 quartic
$$E_\lambda = \bigl\{x_0^2 + x_2^2 + \lambda x_1 x_3 = 0,\quad x_1^2 + x_3^2 + \lambda x_0 x_2 = 0\bigr\} \subset \mathbb{P}^3_{\mathbb{Q}(2^{1/4})}$$
lies identically on $x_0^8 + x_2^8 = x_1^8 + x_3^8$, with exact $j(E_\lambda) = \frac{2\cdot 177^3}{7^4} = \frac{11{,}090{,}466}{2{,}401}$ (intermediate 2-isogenous quotient $w^2 = 2t^4+3t^2+2$ has $j = \frac{740{,}772}{49}$). Quotienting $E_\lambda$ by the order-4 diagonal group $\langle(1,i,-1,-i)\rangle$ via $y_i = x_i^8$ yields a **degree-8 genus-1 plane octic** (`Arithmetic.PlaneOctic`) meeting each of the 4 coordinate lines $y_i = 0$ in one smooth 8-fold hyperflex, whose normalization has exact **$j = 432/7$** and whose four hyperflex marks lie in the **cyclic order-4 torsion orbit**! This proves `N ≠ 8` in `FourTermEquation.lean` is mathematically forced and supplies nonconstant elliptic functions satisfying $f^8+g^8+h^8=1$ (refuting Ng–Yeung 2016 and Li–Yi–Korhonen 2024).

**Open Classification Question (Solve Completely!):**
1. Earlier exact enumeration showed there are **72 labeled degree-9 Belyi dessins** of passport $(7,1,1)^3$ (for $\beta = -u'/v' : E \to \mathbb{P}^1$) and **19 orbits** of valid unordered $E[8]$ torsion triples (2,487 triples) satisfying $2\sum_{i=1}^4 (P_i - P_1) = 0$ and $P_4 = B$ ($8B = 0$).
2. **Match $E_\lambda / G_4$ ($j = 432/7$) explicitly to its exact Belyi map $\beta$ and dessin orbit among the 72**, compute its exact monodromy triple in $S_9$, and **determine whether ANY OTHER non-isomorphic genus-1 curve (among the remaining 72 dessins / 19 torsion orbits) yields a degree-1 four-hyperflex plane octic on $\sum_{i=0}^3 c_i x_i^8 = 0$** (or prove $j = 432/7$ is unique up to projective equivalence / twists!).
3. Also check whether **any higher-degree $d > 1$** elliptic curve on $\sum c_i x_i^8 = 0$ exists (beyond covers of $E_\lambda / G_4$).

## Part II — CM Torsion Strength Test (Attack #8)
**Verified Breakthrough Already Proved (`B11`):**
For any prime $p \equiv 3 \pmod 4$, $k = \mathbb{Q}(\sqrt{-p})$, $H = k(j)$ ($[H:\mathbb{Q}] = 2h(-p)$), $E/H$ CM by $\mathcal{O}_k$, $\pi = \sqrt{-p}$, Weil pairing gives $\det(E[p]) = \chi^2 = \omega_p$. Twisting $E/H$ by $\eta = \chi^{(p-1)/2}$ puts all $p$ points of $E'[\pi]$ over $H(\zeta_p) \subset H\mathbb{Q}^{\mathrm{cm}}$, so `TorsionConjecture.lean` (`ack 6`) implies the effective power-saving bound $h(-p) \ge p^{1/C}/(2C)$ ($C = \operatorname{ack}(6,10)$)!
- **Question:** Can you derive an even stronger arithmetic consequence from `TorsionConjecture.lean` at $g \ge 2$ (e.g., CM abelian varieties or composite discriminants $D$), AND pinpoint the *minimum* height/Vojta/ERH input capable of proving `TorsionConjecture` at `ack 6` (only 1 jump above fixed-tower level!) without using `vojtaConst` (`ack 12`)?
