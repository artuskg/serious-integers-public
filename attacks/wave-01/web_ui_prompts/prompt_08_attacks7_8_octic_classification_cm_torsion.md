# Stage-B Campaign 08 (Attacks #7 & #8 — Complete Classification of $N=8$ Elliptic Plane Octics Beyond $j = 432/7$ & Deep Strength Audit of `TorsionConjecture.lean` / `ErdosSzemeredi.lean`)

**Premise & Ground Rules:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` (`FourTermEquation.lean`, `TorsionConjecture.lean`, `ErdosSzemeredi.lean`, `ClassGroupsAndFields.lean`) are mathematically sound. We are in **Stage B (active construction & theorem proving)**. Use Python/SymPy exact arithmetic wherever helpful and deliver complete proofs, exact enumerations, and runnable verification code in one comprehensive response.

---

## Part I — Complete Classification of Four-Hyperflex Elliptic Plane Octics ($N = 8$, Attack #7)
**Already Proved & Machine-Verified (`B13`):**
For $\lambda^4 = 2$, the smooth genus-1 quartic
$$E_\lambda = \bigl\{x_0^2 + x_2^2 + \lambda x_1 x_3 = 0,\quad x_1^2 + x_3^2 + \lambda x_0 x_2 = 0\bigr\} \subset \mathbb{P}^3_{\mathbb{Q}(2^{1/4})}$$
lies identically on $x_0^8 + x_2^8 = x_1^8 + x_3^8$, with exact rational $j(E_\lambda) = \frac{2\cdot 177^3}{7^4} = \frac{11{,}090{,}466}{2{,}401}$ (intermediate 2-isogenous quotient $w^2 = 2t^4+3t^2+2$ has $j = \frac{740{,}772}{49}$). Quotienting $E_\lambda$ by $\langle(1,i,-1,-i)\rangle$ via $y_i = x_i^8$ yields a **degree-8 genus-1 plane octic** (`Arithmetic.PlaneOctic`) with four smooth 8-fold hyperflexes (`y_0+y_2 = y_1+y_3, 4 y_0 y_2 = (y_1^{1/4}+y_3^{1/4})^8`), whose normalization has exact **$j = 432/7$** and whose four marks realize the **cyclic order-4 torsion orbit**! Uniformization yields nonconstant elliptic functions satisfying $f^8+g^8+h^8=1$, **refuting both Ng–Yeung (2016) and Li–Yi–Korhonen (2024)**. Companion smooth genus-1 ($N=6$) and conic ($N=5$) counterexamples prove `N ≥ 7, N ≠ 8` is sharp.

**Your Ambitious Goal for Part I (Solve Completely!):**
1. **Explicit Belyi / Dessin Identification:** Compute the exact degree-9 Belyi map $\beta = -u'/v' : E \to \mathbb{P}^1$ of passport $(7,1,1)^3$ attached to $E_\lambda / G_4$ ($j = 432/7$), exhibit its explicit monodromy triple $(\sigma_0, \sigma_1, \sigma_\infty)$ in $S_9$, and locate its exact orbit among the **72 labeled degree-9 dessins**!
2. **Exhaustive Classification of All 72 Dessins & 19 Torsion Orbits:** Using exact algebra / period / Groebner / modular-curve / Riemann–Roch calculations on $H^0(E, \mathcal{O}(8P_1))$ across all 19 orbits of valid unordered $E[8]$ torsion triples (2,487 triples satisfying $2\sum(P_i-P_1)=0$, $P_4=B$, $8B=0$, excluding the Vandermonde-killed $E[2]$ orbit):
   - Determine **EVERY** degree-1 ($d=1$) four-hyperflex genus-1 plane octic on $\sum_{i=0}^3 c_i x_i^8 = 0$! Is $j = 432/7$ **unique** (up to projective equivalence and twists), or do other $j$-invariants survive?
3. **Higher Degree $d > 1$ & `LevelSeven` Septic Exclusion:** Analyze whether any non-isogeny-descended elliptic curve of degree $8d$ ($d > 1$) lies on a twisted Fermat octic, AND reconstruct the sharpest geometric proof of the `LevelSeven` + `PlaneOctic` architecture (why level-7 forms $7K_{\mathbb{P}^2}+6D=\mathcal{O}(3)$ capture every $N \ge 7$ simultaneously, leaving an $N$-independent exceptional locus whose orbifold curve normalization has general type for $N \neq 8$, including $N = 16$ where slope $< 2$ is required!).

---

## Part II — Deep Strength Audit of `TorsionConjecture.lean` (Attack #8) & `ErdosSzemeredi.lean`
**Already Proved (`B11`):**
By a 3-line Weil-pairing quadratic-twist argument on $E[\sqrt{-p}]$ ($p \equiv 3 \pmod 4$), `TorsionConjecture.lean` (`ack 6`, over $K\cdot\mathbb{Q}^{\mathrm{cm}}$) unconditionally implies the effective power-saving class-number bound $h(-p) \ge p^{1/C}/(2C)$ ($C = \operatorname{ack}(6,10)$)!
**Your Ambitious Goal for Part II:**
1. **Push `TorsionConjecture.lean` to $g \ge 2$ and composite discriminants $D$:** Can `TorsionConjecture` over $K \cdot \mathbb{Q}^{\mathrm{cm}}$ yield effective power-saving lower bounds for **all** imaginary quadratic discriminants $h(-D)$ (or CM fields of degree $2g$, or class-group $p$-ranks / Siegel zeros of quadratic Dirichlet $L$-functions)? Prove the sharpest unconditional deduction!
2. **Minimum proof input for `ack 6`:** Since `TorsionConjecture` sits at `ack 6` (far below `vojtaConst` at `ack 12`!), identify the **exact minimal combination** of fixed-tower `VojtaConjecture` (`tower 5`) / sharp uniform `abc` / ERH + 1 `jump` that can actually prove `TorsionConjecture` over $K \cdot \mathbb{Q}^{\mathrm{cm}}$ (respecting Astra's counterexample $u = (3+4i)/5 \implies x_m^m = u \in \mathbb{Q}^{\mathrm{tr}}(i)$ showing $\mathbb{Q}^{\mathrm{cm}}$ has NO multiplicative height gap!).
3. **Standalone Python/SymPy Verification Script:** Include exact runnable Python/SymPy code verifying the Belyi map $\beta$ of $E_\lambda / G_4$ ($j=432/7$), its monodromy triple in $S_9$, and your orbit classification / CM character checks!
