# Stage-B Campaign 05 (Front 3B — Exact $G$-Equivariant Module-Length / Reduced Positive Index Architecture for `ArtinHolomorphy.lean`)

**Premise & Ground Rules:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` are mathematically sound. We are in **Stage B (active construction & theorem proving)**. Judge every construction strictly by mathematical validity and proved obstructions (no formalization-effort dismissals). Deliver complete constructions, proofs, runnable Python/SymPy checks, and a Lean 4 interface blueprint in one thorough response.

---

## Exact Target & Five Proven Traps
Assuming ERH confines all nontrivial zeros and poles of Artin $L(s,\chi)$ ($L/\mathbb{Q}$ Galois with group $G$) to $\operatorname{Re}(s)=1/2$, Artin holomorphy follows from either:
- **Route 1 (Exact Module Length):** At each $s_0 = \frac{1}{2} + i\gamma$, a generically invertible, holomorphic $G$-equivariant square evaluation $E(s) : P \to Q$ over $R = \mathcal{O}_{\mathbb{C}, s_0}$ such that $L(s,\chi) = u_\chi(s) \det E_\chi(s)$ with $u_\chi \in R^\times$ (giving $\operatorname{ord}_{s_0} L(s,\chi) = \operatorname{length}_R \operatorname{coker} E_\chi \ge 0$); **OR**
- **Route 2 (Quantitative Reduced Positivity):** Finite-dimensional unitary $G$-modules $\mathcal{H}_T$ and equivariant operators $A_{T,f}$ built from an **actual $G$-equivariant bulk quotient** $C_T^{\mathrm{red}} = C_T / B_T^{\mathrm{bulk}}$ such that the corrected Weil explicit form satisfies
  $$Q_\chi(f) = \frac{1}{\chi(1)} \operatorname{Tr}(e_\chi A_{T,f}^* A_{T,f}) + R_{\chi,T}(f), \qquad |R_{\chi,T}(f)| = o_\chi(T)\|f\|_2^2.$$

**Five proven traps any valid construction MUST clear:**
1. **$A_5$ minimal benchmark (`B09`):** $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ is nonnegative on every proper subgroup ($A_4, D_{10}, S_3$) yet has global kernel $-1200$.
2. **Numerical bulk subtraction kills positivity:** $N\mathbb{C}[G] - V_\rho$ is a genuine representation for $N\ge 1$; bulk must be removed as an actual $G$-subobject!
3. **Orientation inversion:** $\prod_v \det(1 - q_v^{-s} F_v) = L(s,\rho)^{-1}$, the *inverse* of $L(s,\rho)$!
4. **Frobenius–Schur drift at $\gamma_0 = 0$:** Because $\nu_\chi = +1$ for all irreps of $A_5$, prime squares force $\limsup_{T\to\infty} \frac{2\operatorname{Re} S_\chi(T,0)}{T c_\psi} \le -\frac{1}{2}$ (not $0$).
5. **Flat-selector non-positivity:** A positive-definite scalar trigonometric polynomial with jet $1 + O((q-1)^3)$ must be constant.

---

## Ambitious Four-Part Deliverable (Attack All Four Thoroughly!)

### Part 1 — Constructing an Actual Equivariant Bulk Quotient & Fixing Orientation ($L$ vs $L^{-1}$)
Design a concrete candidate for **Route 1** (principal-parts / section-to-jets exact sequence $0 \to H^0 \to J \to H^1 \to 0$ over a logarithmic Frobenius-flow base $\mathfrak{X}_L$ or relative Habiro/Witt space) AND **Route 2** (reduced $G$-equivariant Gram operator $A_{T,f}$):
- Explicitly solve the **orientation problem** (why the determinant produces $L(s,\chi)$ in the numerator rather than $L(s,\chi)^{-1}$ in the denominator!).
- Explicitly construct the **equivariant bulk subobject $B_T^{\mathrm{bulk}} \subset C_T$** corresponding to the conductor, gamma, and volume main terms so that taking the quotient $C_T^{\mathrm{red}} = C_T / B_T^{\mathrm{bulk}}$ preserves genuine $G$-module positivity without any $O(T)$ signed remainder!
- Handle ramified primes ($V^{I_v}$ via $j_* \mathcal{F}_\rho$, distinct from Ch. 56's cofiber $B_j$ where $(B_j[1/p])^I = 0$) and $|G|=60$ projector denominators at $2,3,5$.

### Part 2 — Exact Stress Tests on $G = A_5$
Test your candidate explicitly on $G = A_5$:
1. Show mathematically how it rejects $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ (and also $\Theta_2 = -\chi_3 + \chi_{3'} + \chi_5$).
2. Show how it reproduces the exact $-\frac{1}{2}\nu_\chi$ prime-square Frobenius–Schur shift at $\gamma_0 = 0$.
3. Explain how it implies `DedekindConjecture.Compositum` ($\dim V^{H_K\cap H_M} \ge \dim(V^{H_K} + V^{H_M})$) automatically.

### Part 3 — Head-to-Head Comparison: Route 1/2 (Equivariant Index) vs. One-Weight Stepanov $S_{\rho,w}(X) = o_\rho(\sqrt{X})$
Compare the exact missing theorem in Route 1/2 against the one-weight Stepanov route (`B08`). Which one is mathematically weaker / more accessible to prove, and can they be bridged (e.g., deriving $R_{\chi,T}(f) = o(T)$ from a Stepanov slope/vanishing bound on $H^1(C_T^{\mathrm{red}})$)?

### Part 4 — Runnable Python/SymPy Verification Script & Exact Missing Lemma
Provide a runnable Python/SymPy script testing your finite-stage $A_5$ equivariant operator / bulk quotient / Frobenius–Schur drift calculations (including checking $\Theta$'s eigenvalue $-20$ and quadratic form $-1200$), plus the exact formal statement of the single unproved theorem required to finish `ArtinHolomorphy.lean`.
