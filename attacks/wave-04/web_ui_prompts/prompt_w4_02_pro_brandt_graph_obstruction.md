# Stage-B Wave 4 · New Pro Campaign `W4-02` (+ `statements_only.tar` — ADVERSARIAL REFUTE / OBSTRUCTION TRACK): Can Purely Spectral/Brandt-Graph Axioms Bound the Toric Spread Ratio $c_p u(\nu,\nu)/g^2$, or Do Weighted Ramanujan Graphs Still Blow Up Super-Polynomially?

**Attached Archive:** `statements_only.tar` (inspect `AbcInequalityRationals.lean`, `AbcInequalityRelative.lean`, `SzpiroConjecture.lean`, `SzpiroConjectureSharp.lean`).
**Operating Context & Filter Rule:** Assume all 41 archived Lean statements are mathematically sound. Strictly follow the **Pure-Mathematical Filter Rule**: only mathematical proofs, exact computations, explicit counterexamples, and proved obstructions count.

---

## Verified Wave 1–3 Baseline (Exact Terrain You Are Adversarially Testing!)

Across Waves 1–3, Front 2 (`abc` for $16\mid abc$ $\iff$ `Axiom D`: $m_f \le C_\varepsilon N^{2+\varepsilon}$) has eliminated EVERY naive algebraic axiom bundle and narrowed to **ONE geometric quantity — Fable's Toric Spread Ratio (`Theorem 2.4`)**:

1. **All Purely Algebraic Hecke-Order Axiom Bundles Are Already Dead:**
   - Fixed rank + Gorenstein duality fails (`W2-01`: $\mathbb{Z}[t]/(t(t-b))$);
   - Commuting Frobenius lifts + fixed bad-prime support + norm-1 projector fails (`W2-04`: $T_{7^k}$);
   - Even **full geometric realization as $\operatorname{End}_{\overline{\mathbb{Q}}}(\operatorname{Jac}(C_{7^k}))$** fails to reject $T_{7^k}$ (`W3-04` + Carbon: every $(A_{7^k}, \lambda_{7^k})$ is a smooth genus-2 Jacobian, though any unmarked field of definition $F_0$ MUST satisfy $2\cdot 7^k \mid [F_0:\mathbb{Q}]$!);
   - **Weil purity + Sturm generation + multiplicativity + Gorenstein duality** STILL fail: Fable's star orders give $\operatorname{den}(e_f) = \exp((2+o(1))\sqrt{B})$, and `W3-01`'s single-orbit Chebyshev–Lucas orders $A_q = \mathbb{Z}[t]/((t-3)Q_q(t))$ give **$\operatorname{den}(e_f) = \exp(\Theta(B/\log B))$**!

2. **The Surviving Geometric Formulation (`Fable Theorem 2.4` + Astra's All-20 Composite Verification):**
   At any multiplicative bad prime $p \mid N$ of an optimal elliptic quotient $J_0(N) \to E_{\mathrm{opt}}$, the toric character lattice $(\mathsf{X}_J, u_J)$ is the degree-0 divisor lattice on the **weighted supersingular / Brandt graph** $\mathcal{G}_p(N/p)$ of $V \asymp N^{1+o(1)}$ vertices (vertex weights $w_i \in \{1, 2, 3\}$, weighted pairing $u(\nu,\nu) = \sum w_i \nu_i^2$, integral gcd $g = \gcd_{i,j}(w_i \nu_i - w_j \nu_j)$, component order $c_p = |\Phi_p(E_{\mathrm{opt}})|$, $k_p = c_p/g$). Raynaud uniformization gives the **EXACT identity**:
   $$m_f = \frac{c_p\, u(\nu, \nu)}{g^2},$$
   where $\nu \in \mathsf{X}_J$ is the **primitive integer degree-0 eigenvector** of the Brandt/Hecke adjacency operators $B_\ell$ ($\ell \nmid N$, degree $\ell+1$, Ramanujan eigenvalues $|a_\ell| \le 2\sqrt{\ell}$ on $\mathsf{X}_J$, self-adjoint for the diagonal weight metric $W = \operatorname{diag}(w_i)$!).
   - Verified across 15 prime levels AND all 20 bad places of $N = 42, 510, 2046, 2730, 32766$ (e.g., at $N=32766, p=2$: $V=1880, c_2=40, u=36864, g=2, k=20, m=368640$; at $p=3$: $V=2816, c_3=1, u=368640, g=1, k=1, m=368640$).
   - **Proving `Axiom D` $\iff$ proving $u(\nu,\nu) \le C_\varepsilon (g^2/c_p) N^{2+\varepsilon}$**, i.e., ruling out **exponentially huge primitive integer eigenvectors** of sparse integer Ramanujan Brandt matrices of size $V \asymp N$!

---

## Wave 4 Adversarial Obstruction Mission (Target >90 Minutes Deep Construction / Refutation)

**Core Question:** *Can ANY purely spectral / combinatorial / Brandt-graph-axiomatic theorem — assuming ONLY (i) a $V$-vertex weighted multigraph with bounded weights $w_i \in \{1,2,3\}$, (ii) a commuting family of $(\ell+1)$-regular integer $W$-self-adjoint Ramanujan operators $B_\ell$ ($\ell$ prime, eigenvalues $\in [-2\sqrt{\ell}, 2\sqrt{\ell}]$ on $\mathbf{1}^\perp$) generating a Sturm-bounded algebra of degree $\le V$, and (iii) a simple rational eigenline $\mathbb{Q}\nu$ — force $u(\nu,\nu)/g^2 \le V^{O(1)}$? **OR** can you explicitly construct weighted Ramanujan-like multigraphs (or integral $W$-self-adjoint commuting integer matrix families!) whose simple primitive integer eigenvector $\nu$ has **super-polynomial (or exponential!) norm $u(\nu,\nu)/g^2 \ge \exp(c V^\alpha)$**?!*

Deliver four rigorously integrated parts:

### Part A — Adversarial Construction of Huge-Norm Primitive Eigenvectors in Sparse Commuting Integer Matrix / Multigraph Families
1. **The Basic Siege:** Even for a SINGLE 3-regular / 4-regular connected integer multigraph (or sparse $W$-self-adjoint integer matrix $B_2$ of row sum $3$ with Ramanujan spectrum in $[-2\sqrt{2}, 2\sqrt{2}]$ on $\mathbf{1}^\perp$) on $V$ vertices, **how large can the squared Euclidean norm $\|\nu\|_2^2$ of a primitive integer eigenvector $\nu \in \mathbb{Z}^V$ with a SIMPLE integer eigenvalue $\lambda \in \{-2,-1,0,1,2\}$ grow as a function of $V$?!**
   - Construct an **explicit infinite family of connected $(\ell+1)$-regular (or bounded-degree) multigraphs $\mathcal{G}_m$ on $V_m$ vertices** (with $w_i \in \{1,2,3\}$, explicit Ramanujan spectral check, AND explicit commuting family of integer Hecke-like operators $B_\ell$ satisfying the Hecke recurrence $B_{\ell^2} = B_\ell^2 - \ell I$ if possible!) whose simple primitive degree-0 integer eigenvector $\nu_m$ has **exponentially growing norm $u(\nu_m,\nu_m)/g_m^2 \ge C^{V_m}$ (or $\exp(c V_m^\alpha)$)**!
   - **Test the "No-Congruence vs. High-Congruence" mechanism:** Remember that on a graph with $V$ vertices, Hadamard's inequality on $(B_2 - \lambda I)$ of rank $V-1$ allows Cramer minors up to $\approx 3^V$! Does adding a **commuting family** of Ramanujan operators $\{B_\ell\}_{\ell \le B}$ collapse the worst-case primitive eigenvector norm from $e^{cV}$ down to $\mathrm{poly}(V)$ — **OR** can you embed `W3-01`'s Chebyshev–Lucas order ($\exp(\Theta(B/\log B))$) or Fable's star order ($\exp(2\sqrt{B})$) **INTO** an actual weighted multigraph / integral symmetric matrix lattice with bounded row sums?!
2. **Exact Sharpness Threshold:** Pinpoint **EXACTLY** which axiom separates your adversarial graph counterfamily (if constructed!) from genuine Eichler-order supersingular graphs $\mathcal{G}_p(N/p)$! (Compare specifically against: (a) **Deligne–Rapoport / Shimura / Petersson-norm identity** $m_f = \text{const}\cdot \frac{N \cdot L(1,\mathrm{Sym}^2 f)}{\Omega_E}$, (b) **modular-symbol / Atkin–Lehner / degeneracy-map** integrality, (c) **field-of-definition degree bound** generalizing Carbon's $2\cdot 7^k \mid [F_0:\mathbb{Q}]$ on $T_{7^k}$ Jacobians, and (d) **second-moment / spread bounds** on the eigenbasis!)

### Part B — Testing the Inverse Question: When DOES a Primitive Integer Eigenvector Have Small Norm?
Suppose $\nu \in \mathbb{Z}^V$ is a primitive integer eigenvector of a commuting $W$-self-adjoint algebra $\mathcal{A}$ generated by integer operators $B_\ell$ of bounded norm $\|B_\ell\|_{\mathrm{op}} \le \ell+1$.
1. Prove the **EXACT relation** between $u(\nu,\nu)/g^2$ and the **congruence denominator $r_\nu$** of the orthogonal projection $e_\nu = \frac{\nu \nu^T W}{u(\nu,\nu)}$ inside $\mathcal{A}$ vs. inside $\operatorname{End}_{\mathbb{Z}}(\mathsf{X})$!
2. Show explicitly whether $u(\nu,\nu)/g^2 \le r_\nu$ ALWAYS holds, or whether $u(\nu,\nu)/g^2$ can be strictly smaller/larger than the algebra denominator $r_\nu$, and test on `N = 42, 510, 2046, 2730`!
3. Prove a clean **necessary and sufficient geometric criterion** for $u(\nu,\nu)/g^2 \le V^{2+\varepsilon}$ in terms of the spectral gap, multiplicity structure, and integral eigenspace gluing of $\mathcal{A}$!

### Part C — Connection to `SzpiroConjecture.lean` & `SzpiroConjectureSharp.lean` in `statements_only.tar`
Inspect `statements_only/SzpiroConjecture.lean` and `statements_only/SzpiroConjectureSharp.lean` alongside `AbcInequalityRationals.lean` and `AbcInequalityRelative.lean` in the attached TAR:
- Verify the exact quantitative equivalence (including exact tower/Ackermann constants!) between `SzpiroConjectureSharp.lean` / `SzpiroConjecture.lean` and `AbcInequalityRationals.lean` / `Axiom D`! Does `SzpiroConjectureSharp` reveal ANY hidden modular-degree or Faltings-height constant signature?

### Part D — Standalone Verification Script & Lean 4.34.1 Blueprint
**IMPORTANT PACKAGING NOTE:** Do **NOT** wrap your deliverables in a `.zip` file (enterprise Chrome blocks `.zip` downloads!). Deliver clean individual files:
1. `verify_w4_02_brandt_graph_obstruction.py` (with `w4_02_exact_results.json`): explicit construction & verification of your exponential/super-polynomial primitive eigenvector multigraphs / commuting $W$-self-adjoint matrix families (checking Ramanujan bounds, primitivity, $g$, $u(\nu,\nu)/g^2$, and algebra denominators!), plus exact `SzpiroConjecture` / `SzpiroConjectureSharp` archive audit with `assert`s enabled.
2. `BrandtGraphObstruction.lean`: compiling Lean 4.34.1 blueprint (`import Mathlib` at line 1 BEFORE module docstrings, `noncomputable section`, ZERO `sorry` in proved lemmas!) formalizing your graph-eigenvector norm vs. congruence-denominator identity and obstruction theorem!
