# Stage-B Campaign 04 (Front 3A — Complete Non-Abelian One-Weight Stepanov Program for `ArtinHolomorphy.lean` & Converse Automorphy)

**Premise & Ground Rules:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` (`ArtinHolomorphy.lean`, `ExtendedRiemannHypothesis.lean`, `DedekindConjecture.lean`) are mathematically sound. We are in **Stage B (active construction & theorem proving)**. Judge every construction purely by mathematical correctness and proved obstructions. Deliver complete derivations, explicit calculations on $G = A_5$, runnable Python/SymPy checks, and a sharp Lean 4 target statement in one comprehensive response.

---

## Verified Building Blocks & Benchmarks
1. **Universal zero-free smooth divisor weight (`B08`):** Let $\psi \in C_c^\infty([0,1])$ be the infinite convolution of uniform probability measures on $[0, 2^{-j}]$ ($j\ge 1$), and $w(u)=\psi(\log u)$. Its Mellin transform
   $$W(s) = \prod_{j\ge 1} \frac{e^{2^{-j}s} - 1}{2^{-j}s}$$
   has **no zeros in $\operatorname{Re}(s) > 0$**. Thus for any nontrivial irreducible finite-image Artin representation $\rho$ of $G_K$ ($L(s,\rho) = \sum_{\mathfrak{a}} a_\rho(\mathfrak{a})(N\mathfrak{a})^{-s}$, $a_\rho(\mathfrak{a}) = \prod_{v^j\parallel\mathfrak{a}} \operatorname{Tr}(\operatorname{Sym}^j \rho(\mathrm{Frob}_v) \mid \operatorname{Sym}^j(V^{I_v}))$), proving the **single bound**
   $$S_{\rho,w}(X) := \sum_{\mathfrak{a}} a_\rho(\mathfrak{a})\, w(N\mathfrak{a}/X) = o_\rho(\sqrt{X})$$
   unconditionally excludes critical-line poles of every order while permitting critical-line zeros—proving `ArtinHolomorphy.lean`!
2. **Minimal non-abelian $A_5$ benchmark (`B09`):** $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ is the unique minimal-degree (degree 4) $A_5$ virtual character with trivial coefficient 0 that restricts to a genuine character on **every proper subgroup** ($A_4, D_{10}, S_3$ — hence every solvable local decomposition group!), yet $\langle \Theta, \chi_3\rangle = -1$ and its group-algebra kernel gives $-1200$.
3. **Alpöge's verified Nov 2026 GRH engine (`B07`):** `star_inequality` combines: (A) alternating even-length Frobenius cycles $B_s = \sum_i X_{i,s}^P X_{i,s+1}$ bounding truncated elementary divisors $\ell(L/(YL + p^u L))$; (B) Hilbert-space second-moment greedy translate abundance (`FewTranslates`); (C) one global Gram determinant ratio $Z(1)/Z(\xi_\iota)$ with *different* regular twists per prime (`TwistedLattice`); and (D) one-sided prime bound + `Landau.lean` (generalized in `PL1–PL3` to completely-split-prime remainder $R_{\mathrm{sp}}(x) \le C_{L,\varepsilon} x^{-1/2+\varepsilon} \implies$ ERH + off-line Artin zero/pole exclusion).
4. **Borger–de Smit evasion:** Completed local étale algebras $C_p = C \otimes_B \mathbb{Z}_p$ and Frobenius-twisted relative Habiro orders $\mathcal{W}_p(C) = \{(a,b)\in C \times C[q]/\Phi_p(q) : \bar{a} = \varphi_p(\bar{b})\}$ carry prime-local Frobenius with full non-abelian deck group $G$.

---

## Ambitious Four-Part Deliverable (Attack All Four Thoroughly!)

### Part 1 — Full `star_inequality` Construction for $S_{\rho,w}(X) = o_\rho(\sqrt{X})$ on $G = A_5, \rho = \chi_3$
Design an explicit non-abelian generalization of Nov 2026 GRH's `star_inequality` acting directly on the effective-divisor symmetric-power modules $\mathcal{C}_\rho(\mathfrak{a}) = \bigotimes_{v^j\parallel\mathfrak{a}} \operatorname{Sym}^j(V^{I_v})$ (retaining inertia invariants at ramified primes and handling $|A_5| = 60$ isotypic projector denominators at $2, 3, 5$):
- Specify explicitly: (i) the global auxiliary section lattice and local Frobenius-cycle congruence replacing CM theta formal groups; (ii) the short-column elementary-divisor bound on $\operatorname{Sym}^j(V^{I_v})$ (check explicitly on an $A_5$ involution with eigenvalues $(1,-1,-1)$, where $\operatorname{Tr}\operatorname{Sym}^2 = 2 \neq 3 = \operatorname{Tr}(g^2)$!); (iii) second-moment greedy translate abundance & carrying-index budget; and (iv) the multi-twist single-scalar Gram determinant lower bound!
- **Crucial diagnostic:** Does `star_inequality` give $|S_{\rho,w}(X)| \le \frac{C_{\rho,w}}{N}\sqrt{X} + C_{\rho,w,N} X^{1/2-\varepsilon_N}$ (which gives $o(\sqrt{X})$ as $X\to\infty$ then $N\to\infty$ even with huge $C_{\rho,w,N}$!), OR where exactly does the cancellation of $M$ break down when passing from prime-sum Landau positivity to signed divisor sums $a_\rho(\mathfrak{a})$? Prove the exact remaining inequality or obstruction!

### Part 2 — Testing Against $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ & Explaining `DedekindConjecture.Compositum`
- Explicitly verify how your construction catches and rejects $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ (confirming it never degrades to proper-subgroup / monomial Brauer positivity!).
- Explain whether `DedekindConjecture.Compositum` ($\zeta_K \zeta_M \mid \zeta_{KM} \zeta_{K\cap M}$) falls out directly from your construction or requires an additional functorial module structure $K \mapsto M^{G_K}$.

### Part 3 — Crossing $\operatorname{Re}(s) = 1/2$ for Elliptic Curves ($E/\mathbb{Q}$) & Converse-Theorem Automorphy
Alpöge noted that continuing *"over the line"* via *"a particular converse theorem"* *"implies automorphy for a lot of things (including elliptic curves)"*.
- Note that for $E/\mathbb{Q}$ (without Wiles–BCDT!), we do **not** have Brauer meromorphic continuation a priori, so $o(\sqrt{X})$ alone does not cross $\operatorname{Re}(s)=1/2$—crossing requires a power saving $O(X^{1/2-\eta})$ or direct analytic continuation + twisted functional equations to feed **Booker–Krishnamurthy (2014, Thm 1.1)** (*Weil's converse theorem with poles*).
- Analyze concretely what exact analytic package on $S_{E,w}(X)$ (and Dirichlet twists $E \otimes \chi$) a non-abelian Stepanov framework would need to yield elliptic-curve automorphy non-circularly, plus $\mathrm{GL}_3/\mathbb{Q}$ ($A_5$ 3D irreps via JPSS) and $\mathrm{GL}_2/\mathbb{Q}$ (Booker 2003 / Hochfilzer–Oliver 2019 $\nu=0$)!

### Part 4 — Runnable Python/SymPy Verification Script & Lean 4 Target Interface
Provide an exact SymPy script verifying all $A_5$ symmetric-power local Euler coefficients across conjugacy classes $(1, 15, 20, 12, 12)$, $\Theta$'s kernel $-1200$, and any matrix/projector identities from Part 1, plus the exact Lean 4 target statement for the single missing Stepanov estimate.
