# Serious Integers — Arithmetic Framework Investigation & Stage-B Proof Workbench

A multi-model mathematical research & proof-engineering investigation into Levent Alpöge and his colleague's December 8, 2026 announcement and 41-file Lean 4 export (`statements_only.tar`).

**Working Premise:** Assume the 41 announced Lean 4 statements are mathematically sound. Separate what is formally proved or computationally verified from conjecture, refute weak candidate frameworks strictly by mathematical contradiction (*Widerspruch*), explicit counterexample (*Gegenbeweis*), or proved obstruction, and shift from reverse-engineering (**Stage A**) into active mathematical construction and theorem proving (**Stage B**).

---

## Start Here

- **[STATUS.md](STATUS.md)** — Live executive dashboard: current Stage-B multi-LLM relay status, 10-test candidate scorecard, and headline verified results.
- **[PLAN.md](PLAN.md)** — Master research roadmap, methodological rules, and Stage-B iterative relay protocol.
- **[wiki/INDEX.md](wiki/INDEX.md)** — Central parallel-safe Knowledge Workbench:
  - **[10 · Verified Building Blocks](wiki/pages/10-verified-building-blocks.md)** — Ready-to-import proved lemmas (`B01`–`B13`) with exact hypotheses and runnable Python/SymPy checks.
  - **[11 · Ten-Test Spec Suite & Ranked Proof Attacks](wiki/pages/11-spec-tests-and-proof-attacks.md)** — Mandatory pass/fail benchmark suite (`T01`–`T10`) + 8 ranked self-contained Stage-B attack briefs.
  - **[00 · Executive Synthesis](wiki/pages/00-executive-synthesis.md)** — Current architectural synthesis, open chasms, and falsifiable predictions.
  - **Topic Pages (`01`–`09`):** Lean Forensics Catalog (`01`), Hard Filters & Refutations (`02`), Diophantine Engine (`03`), Cyclotomic Jets & Habiro Orders (`04`), Bounded Relations & Logarithmic Determinants (`05`), Hyperbolicity & $H''$ (`06`), Non-Abelian Artin & Converse Theorems (`07`), JoseBrox Repository Audit (`08`), Open Problems Queue (`09`).
- **[attacks/README.md](attacks/README.md)** — Active Stage-B building & proving workspace and standalone verification scripts (`attacks/checks/`).
- **[statements_only/statements_only/](statements_only/statements_only/)** — Read-only reference copy of the 41 extracted Lean 4 statement files (7,424 lines).

---

## Headline Verified Mathematical Results So Far

1. **Explicit Smooth Genus-1 Counterexample at $N = 8$ (Refuting Ng–Yeung 2016 & Li–Yi–Korhonen 2024 on Hayman's $f^8+g^8+h^8=1$):**
   For $\lambda^4 = 2$, the smooth elliptic quartic
   $$E_\lambda = \bigl\{x_0^2 + x_2^2 + \lambda x_1 x_3 = 0,\quad x_1^2 + x_3^2 + \lambda x_0 x_2 = 0\bigr\} \subset \mathbb{P}^3_{\mathbb{Q}(2^{1/4})}$$
   lies identically on $x_0^8 + x_2^8 = x_1^8 + x_3^8$, with exact rational $j(E_\lambda) = \frac{2\cdot 177^3}{7^4} = \frac{11{,}090{,}466}{2{,}401}$ (and 2-isogenous quotient $w^2 = 2t^4+3t^2+2$ of $j = \frac{2^2\cdot 3^3\cdot 19^3}{7^2} = \frac{740{,}772}{49}$). Quotienting by $\langle(1,i,-1,-i)\rangle$ via $y_i = x_i^8$ produces a degree-8 genus-1 plane octic with four 8-fold hyperflexes (`Arithmetic.PlaneOctic`), proving `N ≠ 8` in `FourTermEquation.lean` is mathematically forced and supplying nonconstant elliptic functions satisfying $f^8+g^8+h^8=1$. Companion smooth genus-1 ($N=6$) and conic ($N=5$) counterexamples confirm `N ≥ 7, N ≠ 8` is sharp.
2. **$O_r(1)$ Pooled Selected Cyclotomic Jets vs. Polynomial Width / Sparsity / Mahler Walls:**
   For every fixed jet order $r$ and finite prime set $S$, explicit rational Laurent selectors $F_{r,S}(q) \equiv 1 \pmod{(q-1)^r}$ vanishing on $\Phi_p$ ($p \in S$) achieve exact minimal denominator $D_{r,S} = \prod_{p\in S} p^{\lceil r/(p-1)\rceil}$ and **constant coefficient norm $\|F_{r,S}\|_{\ell^1} = O_r(1)$ independent of $S$** (pooling before Lagrange/Waring correction)—while exact proved lower bounds ($\operatorname{width}(F) \ge \sum(p-1)$, sparsity $\#\operatorname{supp}(F) \ge \max S$, Bernstein/Mahler wall, and $\log D_{r,S} = r\log r + O(r)$ at $S = \{p \le r\}$) show prime-$p$ legs cannot live as characteristic-0 $\mathbb{Z}[\zeta_p]$ divisors inside a single polynomial degree budget.
3. **CM Torsion Implies Effective Power-Saving Class-Number Lower Bound:**
   Via a 3-line Weil-pairing quadratic-twist proof on $E[\sqrt{-p}]$, `TorsionConjecture.lean` (`ack 6`) unconditionally implies $h(-p) \ge p^{1/C}/(2C)$ ($C = \operatorname{ack}(6,10)$) for all primes $p \equiv 3 \pmod 4$.
4. **Universal Zero-Free Smooth Artin Divisor Weight & Minimal $A_5$ Obstruction:**
   Infinite convolution of uniform measures on $[0, 2^{-j}]$ gives a single smooth weight $w(u)=\psi(\log u)$ with everywhere-nonzero Mellin transform $W(s)$ on $\operatorname{Re}(s)>0$ whose $o_\rho(\sqrt{X})$ bound excludes all critical-line Artin poles; and $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ is the unique minimal-degree (degree 4) $A_5$ virtual character with trivial coefficient 0 that is nonnegative on every proper subgroup (hence every local decomposition group) yet has global kernel value $-1200$.
5. **Exact Local Diophantine Machinery:**
   Bordered Schur-complement block determinant $\pi d \det J \in R$ (paying one presentation different + one shared boundary in any dimension) vs. higher-jet quadratic different blowup $d^{-n(n-1)/2}$; exact bounded-relation tangent line $K_N / T_{\mathrm{rel}}$ repairing JoseBrox Ch. 55; Evertse–Ferretti Prop. 17.5 $4^r$ + Plücker cofactor zero-discriminant hyperplane in `EffectiveSubspace.lean`; and two independent proofs of Algebraic Green–Griffiths–Lang over $\mathbb{C}$ from `BombieriLangHeights`/`BombieriLangConjecture`.
