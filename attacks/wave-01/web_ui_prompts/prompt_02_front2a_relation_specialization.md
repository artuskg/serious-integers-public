# Stage-B Self-Contained Prompt 02 (Front 2A): Controlled Specialization of Relation-Preserving Logarithmic Determinants

**Premise:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` are mathematically sound. We are in **Stage B (active building and proving)**. Do NOT reject any mathematical construction based on Mathlib availability or formalization effort—ONLY mathematical contradictions, explicit counterexamples, and proved obstructions count.

## Known Verified Building Blocks
1. **Exact relation-preserving line (`B02`):** On $(0,1,N,N+1,\infty)$ ($N \ge 2$ even), the bounded-relation hull $I_g(N,N+1) = (Y-X-1)$ for $N > 4^g-1$ automatically kills the bad normal direction $d(Y-X-1)$ before inspecting metrics, leaving $K_N = q_N q_{N-1} q_{N+1}\mathbb{Z}(1,1)$ with $\widehat{\deg} K_N = \log \operatorname{rad}(N(N^2-1)) - 2\log N + O(1)$.
2. **Bordered Schur-complement block determinant (`B03`) & Base log-cotangent complex (`B04`):** Over a DVR $R$, $\pi d \det J = \pi \det K + w \operatorname{adj}(K) v \in R$ pays one presentation different $d = \det Q$ and one shared boundary $\pi$ at first order. Intrinsically, $T_{F,S} = \mathbb{L}^{\log}_{(\operatorname{Spec}\mathcal{O}_F, M_S)/\mathbb{Z}}$ has $\log N(\operatorname{Fitt}_0 H^0(T_{F,S})) = \log|D_F| + \sum_{v\in S} \log Nv$. Setting $J_y = \operatorname{Det}\operatorname{fib}(y^*\mathbb{L}^{\log}_{\mathcal{X}/\mathbb{Z}} \to T_{F,S})$, its negative degree is $d_F + N_S(y) - h_{K_X+D}(y) + O(1)$.
3. **Hard obstructions any candidate MUST survive:**
   - *Specialization-index trap:* $\mathbb{Z}[T]/(T^2-N^2)$ has presentation different $2N$ vs. field discriminant $1$.
   - *Higher-jet quadratic different:* Under $t = x^e$, divided-derivative Wronskians lose $d^{-n(n-1)/2}$.
   - *Pointwise conservation & Fibonacci global splitting:* For nonzero $u : L \to M$, $\sum_v w_v \log\|u\|_v = \widehat{\deg} L - \widehat{\deg} M$; consecutive Fibonacci pairs $(F_m, F_{m+1})$ admit unit-norm local splittings everywhere finite, yet every global Bézout splitting has archimedean norm $\gg F_m$.
   - *Fixed-rational-detector wall (`CB22–23`):* Any fixed rational scalar detector $L = \mathcal{O}(\{0\}) \to \mathcal{O}_X^N$ suffers linear finite-place pole loss $\ge m h - O(1)$ on balanced triples ($7p^n + 1$).

## Your Goal (Construct or Prove Sharp Obstruction!)
Work on the benchmark rational log pair $(\mathbb{P}^1, \{0,1,\infty\})$, especially the concrete family $y_N = (N^2-1)/N^2$ ($N$ even) with radical $R_N = \operatorname{rad}(N(N^2-1))$.
1. **Construct** a concrete candidate for a nonzero geometrically/arithmetically produced map $u : J_y^{\otimes w} \to L_y$ ($w \ge 1$) to an independently metrized line $L_y$ (or a multi-twist factorization $\beta_\xi \Theta_\xi = P^\circ$ in $\operatorname{Fact}_{\mathcal{O}}(P^\circ)$ using actual integral maps, never Gram inverses!) aimed at
   $$\frac{\widehat{\deg} L_y + \sum_v n_v \log^+\|u\|_v}{w} \le \varepsilon h_A(y) + C_\varepsilon.$$
2. **Specifically test how to escape `CB22–23` (fixed rational detector pole loss) AND `1/625` / Fibonacci global splitting:** Can an *adaptive* (point-dependent / multi-twist) integral factorization, a syntomic/prismatic $p$-adic Hodge comparison, or a *Gestalten*-descended terminal observable produce the independent lower volume bound needed on $J_y$?
3. If your candidate hits a concrete obstruction on $y_N = (N^2-1)/N^2$ or balanced triples $7p^n + 1$, **prove the exact obstruction theorem** so we can isolate the missing axiom cleanly!
