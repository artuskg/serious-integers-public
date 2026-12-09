# Stage-B Self-Contained Prompt 01 (Front 1): Two-Prime Ghost-Cluster Determinant & Mixed-Prime Root Lemma

**Premise:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` are mathematically sound. We are now in **Stage B (active building and proving)**. Do NOT reject any mathematical construction based on Mathlib availability or formalization effort—ONLY mathematical contradictions, explicit counterexamples, and proved obstructions count.

## Exact Problem
Work in $O = \mathbb{Z}[\alpha]$ where $\alpha = (1+\sqrt{5})/2$ ($\alpha^2 = \alpha + 1$) and $\beta = \alpha^6$ (minimal polynomial $f_6(T) = T^2 - 18T + 1$). Define the two prime-leg ideals in $\mathbb{Z}[T]$:
$$I_2 = (2,\, f_3(T)) = (2,\, T^2 - 4T - 1), \qquad I_3 = (3,\, f_2(T)) = (3,\, T^2 - 3T + 1),$$
and the global evaluation determinant $\Delta(G) = \det_{\mathbb{Z}}(\times G(\beta) : O \to O) = \operatorname{Res}(f_6, G)$.

**Known verified baseline:**
- For $\phi(T) = T^2 + 1$, both $I_2$ and $I_3$ contain $\phi$. Taking $H(T) = \phi(T)^3 (T^2 - 1)$ and $G_k = H^k$ gives $\deg G_k = 8k$, $G_k \in I_2^{3k} \cap I_3^{3k}$, $\Delta(G_k) = (-320 \cdot 324^3)^k = (-5 \cdot 2^{12} \cdot 3^{12})^k \neq 0$ (both $v_2(\Delta) = 12k$ and $v_3(\Delta) = 12k$), and on $|T|=1$, $\max_{|T|=1}|H(T)| = \sqrt{27}$, giving exact coefficient-growth rate
  $$\lim_{k\to\infty} \frac{\log \|G_k\|_{\ell^1}}{3k} = \frac{1}{2}\log 3.$$
- **Forced factor theorem:** At a primitive 12th root of unity $\zeta_{12}$, $\phi(\zeta_{12})^2 = 3\zeta_{12}^2$ and $|N_{\mathbb{Q}(\zeta_{12})/\mathbb{Q}}(\phi(\zeta_{12}))| = 9$. Hence any $G \in (6,\phi)^{3k}$ with $G(\zeta_{12}) \neq 0$ satisfies $\|G\|_{\ell^1}^4 \ge 9^{3k}$, already at least the rate $\frac{1}{2}\log 3$. Therefore **any strict improvement must eventually be divisible by $\Phi_{12}(T) = T^4 - T^2 + 1$** (which costs 4 degrees and multiplies $\Delta$ by $321^2$).
- **Related proved wall:** For rational Laurent cyclotomic selectors $F_{r,S}(q) \equiv 1 \pmod{(q-1)^r}$ vanishing on $\Phi_p$ ($p\in S$), exact minimal denominator $D_{r,S} = \prod_{p\in S} p^{\lceil r/(p-1)\rceil}$ and constant norm $\|F_{r,S}\|_{\ell^1} = O_r(1)$ are attainable, while $\operatorname{width}(F) \ge \sum_{p\in S}(p-1)$, $\#\operatorname{supp}(F) \ge \max S$, and $\log D_{r,S} = r\log r + O(r)$ at $S=\{p\le r\}$ remain hard floors.

## Your Goal (Prove or Refute!)
1. **Can primitive integer polynomials $G_k \in I_2^{3k} \cap I_3^{3k}$ with $\deg G_k \le 8k$, $\Delta(G_k) \neq 0$, and $v_2(\Delta(G_k)), v_3(\Delta(G_k)) \ge 12k$ achieve $\limsup_{k\to\infty} \frac{\log \|G_k\|_{\ell^1}}{3k} < \frac{1}{2}\log 3$?**
   - Either construct an explicit polynomial $G$ (with $\Phi_{12} \mid G$ or higher-degree structure) certifying a strictly smaller $\sup_{|T|=1}|G|^{1/(3k)} < \sqrt{3}$ (verify all valuations, degree, and norm exactly!), **OR**
   - Prove the exact asymptotic lower bound $\liminf \frac{\log \|G_k\|_{\ell^1}}{3k} \ge \frac{1}{2}\log 3$ (e.g., via resultant/Mahler-measure/Fekete/transfinite-diameter or $\mathbb{Z}[\zeta_{12}]$ obstruction!).
2. **Conceptual generalization:** Whatever the answer, what exact change of ambient evaluation space (e.g., $\Lambda$-thickening $I^{\langle n\rangle} = \sum_{d\mid n} d I^{n/d}$, local Frobenius correspondences, or higher-rank vector/module sections instead of scalar polynomials) is required to beat the mixed-prime degree-vs-multiplicity trade-off (passing the horizontal-multiplicity test $v_p((1+p^s)^p-1) = s+1$ vs $ps$ and Mahler's char-$p$ Roth trap)?
