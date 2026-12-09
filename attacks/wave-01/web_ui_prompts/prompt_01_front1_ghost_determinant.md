# Stage-B Campaign 01 (Front 1 — Full Multi-Prime Root Lemma & Ghost-Cluster Determinant Program)

**Premise & Ground Rules:** Assume Levent Alpöge and his colleague's 41 Lean 4 statements in the attached `statements_only.tar` are mathematically sound. We are in **Stage B (active construction & theorem proving)**. Do **NOT** dismiss any mathematical framework because of Mathlib availability or formalization effort—ONLY mathematical contradictions, explicit counterexamples, and proved obstructions count. Use Python/SymPy exact arithmetic wherever helpful, and deliver complete proofs, explicit constructions, exact code, and a Lean 4 interface blueprint in a single comprehensive response.

---

## Verified Starting Point
1. **Two-prime golden-ratio benchmark:** In $O = \mathbb{Z}[\alpha]$ ($\alpha=(1+\sqrt{5})/2$, $\beta=\alpha^6$, $f_6(T)=T^2-18T+1$), let $I_2 = (2, T^2-4T-1)$, $I_3 = (3, T^2-3T+1)$, and $\Delta(G) = \det_{\mathbb{Z}}(\times G(\beta): O\to O) = \operatorname{Res}(f_6, G)$.
   - For $\phi(T) = T^2+1 \in I_2 \cap I_3$, taking $H = \phi^3(T^2-1)$ and $G_k = H^k$ gives $\deg G_k = 8k$, $G_k \in I_2^{3k} \cap I_3^{3k}$, $\Delta(G_k) = (-5\cdot 2^{12}\cdot 3^{12})^k \neq 0$, and exact coefficient-growth rate $\lim_{k\to\infty}\frac{\log\|G_k\|_1}{3k} = \frac{1}{2}\log 3$.
   - Any strict improvement must eventually satisfy $\Phi_{12}(T) = T^4-T^2+1 \mid G$ (since $|N_{\mathbb{Q}(\zeta_{12})/\mathbb{Q}}(\phi(\zeta_{12}))| = 9$).
2. **Proved mixed-prime walls & building blocks:**
   - Characteristic-free filtered root lemma: $t^n - \mu^n \in I^{\langle n\rangle} := \sum_{d\mid n} d\,(t-\mu)^{n/d}$ in every commutative ring (with $W(\mathbb{Z}/6)$ torsion-free and $F_n([t]-[\mu]) = [t^n]-[\mu^n]$ in big Witt / $\Lambda(R)$).
   - Horizontal-multiplicity obstruction: $v_p((1+p^s)^p-1) = s+1 \neq ps$ (odd $p, s\ge 1$), so vertical torsion length $(p-1)\log p$ cannot be credited as horizontal order.
   - Pooled selected cyclotomic jets: for any fixed $r$ and finite prime set $S$, $F_{r,S}(q) \equiv 1 \pmod{(q-1)^r}$ vanishing on $\Phi_p$ ($p\in S$) attains minimal denominator $D_{r,S} = \prod_{p\in S} p^{\lceil r/(p-1)\rceil}$ and constant norm $\|F_{r,S}\|_{\ell^1} = O_r(1)$, while $\operatorname{width}(F) \ge \sum_{p\in S}(p-1)$, $\#\operatorname{supp}(F) \ge \max S$, Bernstein/Mahler wall, and $\log D_{r,S} = r\log r + O(r)$ at $S=\{p\le r\}$ block 1-variable polynomial degree arguments.
   - Mahler char-$p$ trap: over $\mathbb{F}_p((T^{-1}))$, $\alpha = \sum T^{-q^j}$ disproves Roth's exponent 2 *because* Frobenius is additive.

---

## Ambitious Four-Part Deliverable (Attack All Four Thoroughly!)

### Part 1 — Exact Resolution of the Two-Prime Ghost-Cluster Determinant Rate
Decide completely whether primitive integer polynomials $G_k \in I_2^{3k} \cap I_3^{3k}$ with $\deg G_k \le 8k$, $\Delta(G_k) \neq 0$, and $v_2(\Delta), v_3(\Delta) \ge 12k$ can achieve $\limsup_{k\to\infty} \frac{\log\|G_k\|_1}{3k} < \frac{1}{2}\log 3$:
- Run systematic exact search (LLL / integer LP / $\Phi_{12}$-divisible families / higher multiples $k=1,2,3,4$) AND analyze transfinite diameter / Fekete / resultant lower bounds on $|T|=1$ with $(I_2\cap I_3)^{3k}$ constraints.
- Either **construct an explicit beating polynomial** (with exact verified degree, $v_2, v_3$, $\sup_{|T|=1}|G|^{1/(3k)} < \sqrt{3}$, and exact SymPy script) **OR prove the sharp asymptotic lower bound** $\ge \frac{1}{2}\log 3$ (identifying the exact optimal rate even if $\deg G_k \le c k$ varies as a function of $c > 6$!).

### Part 2 — Replacing Scalar Degree with an Intrinsic Multi-Prime Ambient Object
Design a **concrete, fully specified candidate definition** for a multi-prime Stepanov root lemma over $\mathbb{Z}$ (beyond 1-variable $\mathbb{Q}[q,q^{-1}]$) that passes ALL FOUR simultaneous constraints:
1. Genuine prime-coupled multiplicity across distinct primes ($p=2,3$ on $\mathbb{Z}/6$ and $\alpha=(1+\sqrt{5})/2$, not decoupled parallel $\Phi(x)=3x^2-2x^3$);
2. Charges $\sum \log p$ instead of $\sum (p-1)$ polynomial width;
3. Respects horizontal multiplicity $v_p((1+p^s)^p-1) = s+1$ without conflating it with vertical torsion length;
4. Avoids Mahler's char-$p$ inseparability trap (remains consistent with `EffectiveRoth.lean`).
Explicitly evaluate big Witt / $\Lambda$-thickening ($I^{\langle n\rangle}$ + Bost slope), Nov-2026-GRH alternating Frobenius cycles $B_s = \sum X_{i,s}^P X_{i,s+1}$ on truncated elementary divisors $\ell(L/(YL+p^u L))$, and local Frobenius-correspondence bundles ($\mathcal{W}_m(C)$ / $p$-adic jet fibers).

### Part 3 — Exact Two-Prime Benchmark Calculation on Your Candidate Definition
Test your best candidate definition on an explicit two-prime ($p=2,3$) arithmetic example (both on $\alpha=(1+\sqrt{5})/2$ and on a rational $abc$-triple or Roth approximation $\sqrt[3]{2}$): compute the exact auxiliary matrix/module dimension, finite-place elementary-divisor gain, archimedean norm, and check whether the product-formula inequality closes with room to spare—or isolate the exact algebraic term where it falls short!

### Part 4 — Standalone SymPy Verification Script & Lean 4 Definition Blueprint
Provide:
1. Complete exact Python/SymPy verification code for Parts 1 and 3 (zero floating-point claims).
2. A crisp Lean 4 structure/theorem signature for your candidate multi-prime root lemma and exact statement of the single unproved analytic/arithmetic lemma needed to complete it.
