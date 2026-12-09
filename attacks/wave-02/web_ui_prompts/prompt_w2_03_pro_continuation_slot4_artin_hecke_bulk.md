# Stage-B Wave 2 — Pro Mega-Frontier 03 (Surgical Continuation of Slot 4): $A_5$ Brauer–Hecke Lattice ($L=J/R$, $J^2=PQR$), Selberg-Class Countermodel Test, and Cross-Prime Two-Leg Bulk Saturation

**Continuation context:** You already have `statements_only.tar`, `StepanovTarget.lean`, and `a5_stepanov_checks.py` in this session (including your integral regular-group-algebra commuting deck + Frobenius construction without dividing by $60$). Do NOT re-derive your Turn 1 work. Absorb the new exact breakthroughs from our parallel Astra + Carbon Front 3 runs below and push straight through the remaining open wall!

**Depth mandate (do NOT stop early):** Do NOT settle for restating missing hypotheses. For each part below, deliver either a **complete proof**, an **explicit constructed countermodel**, or a **sharp proved impossibility theorem** with exact machine-checked Python/SymPy calculations and an updated Lean 4 interface.

---

## 1. New Verified Wave 1 Front 3 Breakthroughs (Injected Launchpad)

1. **Exact $A_5$ Hecke Identities (Astra, including ALL ramified Euler factors!):**
   - Let $G = A_5$, $U = C_5$, $K = V_4$, and $\lambda$ a nontrivial character of $U$ with $\chi_3|_U = 1 + \lambda + \bar\lambda$.
   - Let $R(s)$ be the degree-12 Hecke $L$-function induced from $\lambda^2$ on $U$, $J(s)$ the degree-15 Hecke $L$-function induced from a nontrivial quadratic character on $K$, $P(s)$ from the quadratic character of $N_G(U)/U$, and $Q(s)$ from $\lambda$ on $U$. All four $J, R, P, Q$ are **entire**, and identically (including all ramified Euler factors):
     $$L(s, \chi_3) = \frac{J(s)}{R(s)}, \qquad J(s)^2 = P(s)\,Q(s)\,R(s).$$
   - Writing their vanishing orders at $s_0$ as $(p, q, r, j)$ gives $2j = p + q + r$. **Every simple zero of $R$ is automatically covered ($r=1 \implies j \ge 1$)!**
   - Off $s_0 = 1/2$, a pole of $L(s,\chi_3)$ requires $p = q = 0$ and $r \ge 2$ (first case: $(p,q,r,j) = (0,0,2,1)$).
   - At $s_0 = 1/2$, the orthogonal root number $w(\chi_3) = +1$ (Fröhlich–Queyrut) forces **even** central order for $L(s,\chi_3)$, ruling out $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ itself ($m_{\chi_3}(0) = -1$) and making $2\Theta$ ($p=q=0, r=4, j=2$) the first parity-compatible central obstruction!
   - Astra also constructed an explicit $15\times 12$ integral coefficient inclusion $V_R \hookrightarrow V_J$ (Gram eigenvalues $10, 5, 2$, sharp residual ranks $9$ at $2$ and $11$ at $5$, exact saturation index $2^{12}\cdot 5\cdot 41^4$, zero loss at $3$, preserving all inertia stalks), and proved the quadratic off-diagonal equivalence: $S_{\chi_3,w}(X) = o(\sqrt{X}) \iff \sum_{m\ne n} a_{\chi_3}(m)\overline{a_{\chi_3}(n)}w(m/X)w(n/X) = -C_{\chi_3,w} X + o(X)$.

2. **Integral Lattice, Inert 2-Cycle, Four Obstructions, and Equivariant Pythagorean Weil Identity (Carbon):**
   - Denominator-free $\mathrm{SL}_3(\mathbb{Z}[\phi])$ lattice $V_0$ with primitive $G_{\mathrm{prim}}$ ($\det = 2$, pos-def at BOTH $\sigma_1,\sigma_2$); prime-local Witt stalks $\mathcal{F}_{\chi_3,p}^{\mathrm{sat}}$ matching `ArtinHolomorphy.lean` across all 15 $(I_p \trianglelefteq D_p)$ pairs; exact `GT6` SNF defects ($|\mathcal{D}(\chi_3)| = 2^{28}\cdot 5^{18}$, zero defect at $p=3$).
   - **Inert-prime 2-cycle:** For $p \equiv \pm 2 \pmod 5$, $\bar\phi^p = 1-\bar\phi$ sends $\chi_3 \mapsto \chi_{3'}$, so `GT1` MUST use the Galois-alternating 2-cycle $V_{\chi_3} \xrightarrow{p} V_{\chi_{3'}} \xrightarrow{p} V_{\chi_3}$ (the untwisted biform fails mod 7 on 59/60 elements; the 2-cycle passes 60/60).
   - **Four proved obstructions:**
     - `3A-1` (Divisor-Exponent Wall): `GT1` needs $j \ge p$ inside $\operatorname{Sym}^j$, impossible for $p > \log X/\log\log X$ inside $n \in [X, eX]$ → multiplicity $M_{\mathrm{aux}} \gg p$ must live on an external auxiliary bundle.
     - `3A-2` (Squarefree Simple-Pole Masking): $\operatorname{ord}_{1/2} L^\flat(s,\chi_3) = \operatorname{ord}_{1/2} L(s,\chi_3) + 1$ (reconciled with Astra: masks simple central poles, leaves even central poles $\ge 2$ exposed after removing $(n,210)=1$!).
     - `3A-3` ($\mathbb{Q}$-Rational Blindness to $\Theta$): $\langle \Theta, W \rangle \ge 0$ for EVERY $\mathbb{Q}$-rational representation $W$ of $A_5$! Any $\sigma_1 \leftrightarrow \sigma_2$ symmetric Frobenius congruence cannot reject $\Theta$; breaking symmetry via $(C_{5A}-C_{5B})$ or single-embedding $\sigma_1$ positivity is mandatory.
   - **Exact Equivariant Pythagorean Weil Identity:** For the ramified two-leg operator $\mathcal{D}_T(f_T) = (\sqrt{w_{p,r}} \widetilde{D}_{p,r}(f_T))_{p^r \le e^T}$ and any $A_5$-equivariant bulk subspace $B_T^{\mathrm{bulk}} \subseteq \widetilde{J}_T$,
     $$\mathcal{W}_\chi(f_T) = \underbrace{\frac{1}{\chi(1)}\operatorname{Tr}(L(e_\chi) A_{T,f}^* A_{T,f})}_{\ge 0} + \underbrace{\left[\frac{1}{\chi(1)}\operatorname{Tr}(L(e_\chi)\mathcal{D}_T(f_T)^* \Pi_{\mathrm{bulk}} \mathcal{D}_T(f_T)) - B_\chi(T) + A_\chi(f_T)\right]}_{R_{\chi,T}(f_T)},$$
     reducing pole exclusion at ANY $s_0 = \frac{1}{2}+i\gamma_0$ to the **one-sided lower bound** $R_{\chi_3,T}(f_{T,\gamma_0}) \ge -o(T)$ (cross-prime two-leg bulk saturation $\ge B_{\chi_3}(T) - o(T)$), while prime-decoupled bulk fails exponentially ($\Omega(e^{T/2})$) and single-leg diagonal gets only $\frac{1}{2} B_{\chi_3}(T)$.

---

## 2. Your 4-Part Deep Continuation Mission

### Part A — Full $A_5$ Brauer–Hecke Lattice & Definitive Selberg-Class Countermodel Test
1. Compute the **complete lattice of ALL multiplicative identities** among all monomial Hecke $L$-functions induced from subgroups of $A_5$ ($A_4, D_{10}, S_3, V_4, C_5, C_3, C_2, 1$) and the five irreducible Artin $L$-functions ($1, \chi_3, \chi_{3'}, \chi_4, \chi_5$).
   - Do additional identities (beyond $J^2 = PQR$) force ANY new inequality linking $(p, q, r, j)$ and the vanishing orders of $\chi_{3'}, \chi_4, \chi_5$? In particular, check the minimal negative-cone rays of the full $A_5$ Brauer–Hecke cone (with functional-equation root-number parities enforced at $s = 1/2$)!
2. **Definitive Selberg-Class / Analytic Countermodel Theorem:**
   - Can you construct an explicit **formal Selberg-class / Artin-like $L$-function system** (valid Euler products or Dirichlet series with functional equations, exact $A_5$ Brauer–Hecke identities, orthogonal root numbers $+1$, ERH, and nonnegativity of all monomial Hecke $L$-functions) that STILL has a pole of $L(s,\chi_3)$ at some $s_0 = \frac{1}{2}+i\gamma_0$ (e.g. $(0,0,2,1)$ off center or $(0,0,4,2)$ at $s_0 = 1/2$), **OR** do the Brauer–Hecke identities + analytic/positivity/Selberg-class axioms already prohibit it?
   - Prove whichever is true! (Be ruthless: check whether Selberg's orthogonality / prime-number-theorem / Rankin–Selberg positivity on $L(s, \chi_3 \otimes \bar\chi_3) = \zeta(s) L(s, \chi_3) L(s, \chi_5)$ or $L(s, \mathrm{Sym}^k \chi_3)$ adds anything non-tautological!)

### Part B — Lifting $V_R \hookrightarrow V_J$ to Zero Jets & Breaking the $\frac{1}{2}$-Bulk-Saturation Wall
1. **Hecke-Jet Lift:** Given Astra's exact integral $15\times 12$ inclusion $V_R \hookrightarrow V_J$ (sat. index $2^{12}\cdot 5\cdot 41^4$) and your Turn 1 integral regular-group-algebra realization, what exact global operator / Frobenius correspondence lifts $V_R \hookrightarrow V_J$ from local coefficient stalks to an injection of spectral zero-jet modules $\mathrm{Jet}_{s_0}(R) \hookrightarrow \mathrm{Jet}_{s_0}(J)$?
2. **Cross-Prime Two-Leg Bulk Saturation (Beating $\frac{1}{2} B_{\chi_3}(T)$!):**
   - Explicitly construct candidate **cross-prime global test spaces $S_T$** mapping into $\widetilde{J}_T = \bigoplus_{p^r \le e^T} L^2(\mathbb{R})\otimes \mathbb{C}[A_5] e_{I_p}$ (using global Mellin/Weil/idele-class/theta/Poincaré-series or global units/algebraic integers of $L/\mathbb{Q}$, breaking $\sigma_1 \leftrightarrow \sigma_2$ via $(C_{5A}-C_{5B})$ and respecting the inert-prime 2-cycle!).
   - Numerically evaluate the exact bulk saturation ratio
     $$\rho_{\mathrm{bulk}}(T) := \frac{\frac{1}{3}\operatorname{Tr}(L(e_{\chi_3})\mathcal{D}_T(f)^* \Pi_{\mathrm{bulk}} \mathcal{D}_T(f))}{B_{\chi_3}(T)}$$
     on concrete $A_5$ quintics ($t^5-t^4-18t^3-15t^2+13t+3$ ramified only at $41959$, and $x^5+20x+16$ of discriminant $(2^8 5^3)^2$)! Does your cross-prime $S_T$ strictly beat the $\frac{1}{2}$ single-leg barrier (e.g. reaching $0.7, 0.9, 1 - o(1)$)? If it stalls at a sharp fraction $\alpha < 1$, prove WHY and identify the exact global arithmetic input required to close $\alpha \to 1$!

### Part C — External-Multiplicity Seesaw (`Target-3A`) & Universal Generalization to `ArtinHolomorphy.lean`
1. Remember `ArtinHolomorphy.lean` in the attached archive holds for **ALL** number fields $K$ and **ALL** nontrivial irreducible $\rho$ of arbitrary dimension $d$ (reduced to $\mathbb{Q}$ via Artin induction).
2. Design the sharpest concrete external auxiliary bundle $\mathcal{A}_N$ over $\mathbb{Z}[\phi]$ (escaping both `3A-1` $j < p$ and `3A-3` $\mathbb{Q}$-rational blindness!) that pairs with $\bigoplus_{X \le n \le eX} \mathcal{C}_{\chi_3}(n)$ to attack the $1/N$-contracting bound $|S_{\chi_3,w}(X)| \le \frac{C}{N}\sqrt{X} + O_N(X^{1/2-\varepsilon_N})$ — and test explicitly whether the off-diagonal sum $\sum_{m\neq n} a_{\chi_3}(m)\overline{a_{\chi_3}(n)}w(m/X)w(n/X) = -C_{\chi_3,w} X + o(X)$ can be obtained from a finite-dimensional Stepanov/Arakelov seesaw (or prove a sharp quantitative obstruction if it cannot!).
3. Compare the three surviving routes to `ArtinHolomorphy.lean` — (i) `Target-3A` external-multiplicity seesaw, (ii) `Target-3B` Pythagorean cross-prime two-leg bulk saturation, (iii) Hecke-jet injection + converse theorem (Booker–Krishnamurthy / Cogdell–Piatetski-Shapiro) — and prove which mechanism can unify with Alpöge's `ConstantZero` / `star_inequality` for arbitrary $(G, \rho)$!

### Part D — Exact Verification Script & Updated `StepanovTarget.lean`
1. Update/deliver `verify_w2_03_a5_hecke_bulk.py` checking all Brauer–Hecke lattice rays, your Selberg-class countermodel or impossibility proof, and exact numerical bulk saturation ratios $\rho_{\mathrm{bulk}}(T)$ on both concrete $A_5$ quintics.
2. Deliver an updated `StepanovTarget_v2.lean` incorporating the inert-prime 2-cycle, the $\sigma_1$-asymmetry condition, the $J^2 = PQR$ multiple-zero interface, and the one-sided Pythagorean bulk saturation target.
