# Stage-B Self-Contained Prompt 05 (Front 3B): Reduced $G$-Equivariant Section-to-Jets Index & Critical-Line Positivity for `ArtinHolomorphy.lean`

**Premise:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` are mathematically sound. We are in **Stage B (active building and proving)**. Judge all constructions purely by mathematical validity and proved obstructions.

## Exact Problem
Assuming ERH has localized all nontrivial zeros and poles of Artin $L$-functions $L(s, \chi)$ for a finite Galois extension $L/\mathbb{Q}$ ($G = \operatorname{Gal}(L/\mathbb{Q})$) to $\operatorname{Re}(s) = 1/2$, Artin holomorphy is equivalent to either:
- **(Route 1 — Exact Module Length):** At each $s_0 = \frac{1}{2} + i\gamma$, constructing a generically invertible, holomorphic $G$-equivariant square evaluation map $E(s) : P \to Q$ over the DVR $R = \mathcal{O}_{\mathbb{C}, s_0}$ such that $L(s, \chi) = u_\chi(s) \det E_\chi(s)$ with $u_\chi \in R^\times$ (correct orientation: $L$, NOT $L^{-1}$!), giving $\operatorname{ord}_{s_0} L(s,\chi) = \operatorname{length}_R \operatorname{coker} E_\chi \ge 0$; **OR**
- **(Route 2 — Quantitative Reduced Positivity):** Constructing finite-dimensional unitary $G$-modules $\mathcal{H}_T$ and equivariant operators $A_{T,f}$ after removing the bulk as an **actual $G$-equivariant subobject** $C_T^{\mathrm{red}} = C_T / B_T^{\mathrm{bulk}}$ such that the corrected Weil explicit form satisfies
  $$Q_\chi(f) = \frac{1}{\chi(1)} \operatorname{Tr}(e_\chi A_{T,f}^* A_{T,f}) + R_{\chi,T}(f), \qquad |R_{\chi,T}(f)| = o_\chi(T)\|f\|_2^2.$$

## Known Traps Any Candidate MUST Avoid
1. **$A_5$ minimal benchmark:** $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ is nonnegative on all proper subgroups ($A_4, D_{10}, S_3$) and invisible to Dedekind zeta quotients, yet has group-kernel quadratic form $-1200$.
2. **Numerical bulk subtraction kills positivity:** $N\mathbb{C}[G] - V_\rho$ is a genuine representation for $N \ge 1$; subtracting bulk numerically rather than quotienting by an actual $G$-subobject can hide a negative constituent of $O(T)$ size!
3. **Orientation inversion:** $\prod_v \det(1 - q_v^{-s} F_v)$ equals $L(s,\rho)^{-1}$, NOT $L(s,\rho)$.
4. **Frobenius–Schur drift at $\gamma_0 = 0$:** Because $\nu_\chi = +1$ for all irreps of $A_5$, prime squares contribute a strict shift forcing $\limsup_{T\to\infty} \frac{2\operatorname{Re} S_\chi(T,0)}{T c_\psi} \le -\frac{1}{2}$ (not $0$).
5. **Flat-selector non-positivity:** A positive-definite scalar trigonometric polynomial flat to order $\ge 3$ at $q=1$ must be constant.

## Your Goal
Construct the most concrete, mathematically rigorous candidate for **Route 1** or **Route 2** on $L/\mathbb{Q}$ with $G = A_5$ (keeping full inertia invariants $V^{I_v}$ at ramified primes and controlling $|G|=60$ integral projector denominators at $2,3,5$). Specifically:
1. Show how the global bulk subobject $B_T^{\mathrm{bulk}}$ is removed *equivariantly* without losing positivity, AND how the orientation $L$ vs $L^{-1}$ is achieved (e.g., principal-parts sequence $H^0 \to J \to H^1$).
2. Test your construction explicitly against $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ and the $-\frac{1}{2}\nu_\chi$ prime-square shift at $\gamma_0 = 0$.
3. Identify the exact single unproved lemma that would close the $o(T)$ remainder or holomorphic unit comparison!
