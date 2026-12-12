# Serious Integers

This workbench studies the 41 Lean statements released with the December 2026 arithmetic geometry announcement. The statements supply the targets. Paper proofs, finite checks and kernel certification have separate records.

**Wiki Pass v24 · 13 December 2026 · through `7efd5b8`**

**Gate C: 0/6.** ABC, AXD, ERH, ARTIN, DED and GEOM are all **open**. [Six anchors](STRENGTH_LEDGER.md)

[Status](STATUS.md) · [Wiki index](wiki/INDEX.md) · [Proofs and reviews](wiki/pages/10-verified-building-blocks.md#pass-v24-evidence) · [Timestamp receipts](timestamps/README.md)

## What the evidence supports

**[Cross-Family Verified]** **CM factors and abc.** All three Lang–Silverman clauses have a paper proof for every CM surface and mixed products of simple CM factors of dimension at most two. Separately, literal genus-two BMY implies bounded-degree abc for every positive slack with a free intercept. BMY itself remains open. [B563](wiki/pages/10-verified-building-blocks.md#b563-every-cm-surface-and-their-mixed-products) · [B551](wiki/pages/10-verified-building-blocks.md#b551-b486-promoted-at-paper-level)

**[Cross-Family Verified]** **Conductor 41959.** A two-channel test detects a pole hidden by its partner. Harmonic bounds exclude central order seven. Orders one, three and five remain possible. The escape threshold using published estimates is $0.83229751058563\ldots$. [B557](wiki/pages/10-verified-building-blocks.md#b557-the-published-sieve-bound-and-paired-coefficients) · [B553](wiki/pages/10-verified-building-blocks.md#b553-excluding-central-order-seven) · [B562](wiki/pages/10-verified-building-blocks.md#b562-detecting-a-compensated-pole)

**[Single-Family Paper Proof — Pending Independent Cross-Family Audit]** **Still under review.** The proposed bound for all CM dimensions is $(2D)^{2\,684\,354\,560g^{10}}$. The non-CM elliptic-product argument assumes (A5) and degree controls. A moving order-five model survives all 149 tests. [B570](wiki/pages/10-verified-building-blocks.md#b570-the-proposed-extension-to-all-cm-dimensions) · [B567](wiki/pages/10-verified-building-blocks.md#b567-opposite-poles-and-conditional-non-cm-products) · [B572](wiki/pages/10-verified-building-blocks.md#b572-many-twists-at-one-conductor)

**[Qualified / Disputed / Repaired — Active Errata]** The all-rank Vojta reduction still needs geometric descent. The sharper sieve decimal uses uncertified quadratures. The period-frame tests require the original labels. [B528](wiki/pages/10-verified-building-blocks.md#b528-the-sparse-real-exponent-and-the-linear-vojta-argument) · [B553](wiki/pages/10-verified-building-blocks.md#b553-excluding-central-order-seven) · [B568](wiki/pages/10-verified-building-blocks.md#b568-the-torus-minimum-and-the-normalized-surplus)

**[External Unaudited Claim — Under Active Hostile Audit]** On 12 December 2026 `openai/math` at `0a7d702b` released 12 manuscripts in Families 382–384. Their arithmetic tensor geometry, abc/Vojta/Zilber–Pink and Dedekind ERH claims are under active triple-family hostile review. They receive zero Gate C credit. [B573](wiki/pages/10-verified-building-blocks.md#b573-twelve-external-manuscripts-and-two-conditional-tests)

The audited baseline covers [96 Lean modules](wiki/pages/08-lean-inventory.md#lean-register-at-pass-v22). The [41-file graph](wiki/pages/01-dependency-graph.md#the-41-file-register-at-pass-v22) retains 21 free and 28 printed generators. [Pass v24 receipts](wiki/pages/09-changelog.md#pass-v24--13-december-2026) cover 56 new submissions and 310 archived in total.

## Foundational verified results

1. **Explicit Smooth Genus-1 Counterexample at $N = 8$ (Refuting Ng–Yeung 2016 & Li–Yi–Korhonen 2024 on Hayman's $f^8+g^8+h^8=1$):**
   For $\lambda^4 = 2$, the smooth elliptic quartic
   $$E_\lambda = \bigl\{x_0^2 + x_2^2 + \lambda x_1 x_3 = 0,\quad x_1^2 + x_3^2 + \lambda x_0 x_2 = 0\bigr\} \subset \mathbb{P}^3_{\mathbb{Q}(2^{1/4})}$$
   lies identically on $x_0^8 + x_2^8 = x_1^8 + x_3^8$, with exact rational $j(E_\lambda) = \frac{2\cdot 177^3}{7^4} = \frac{11{,}090{,}466}{2{,}401}$ (and 2-isogenous quotient $w^2 = 2t^4+3t^2+2$ of $j = \frac{2^2\cdot 3^3\cdot 19^3}{7^2} = \frac{740{,}772}{49}$). Quotienting by $\langle(1,i,-1,-i)\rangle$ via $y_i = x_i^8$ produces a degree-8 genus-1 plane octic with four 8-fold hyperflexes (`Arithmetic.PlaneOctic`), proving `N ≠ 8` in `FourTermEquation.lean` is mathematically forced. Companion smooth genus-1 ($N=6$) and conic ($N=5$) counterexamples confirm `N ≥ 7, N ≠ 8` is sharp.
2. **$O_r(1)$ Pooled Selected Cyclotomic Jets vs. Polynomial Width / Sparsity / Mahler Walls:**
   For every fixed jet order $r$ and finite prime set $S$, explicit rational Laurent selectors $F_{r,S}(q) \equiv 1 \pmod{(q-1)^r}$ vanishing on $\Phi_p$ ($p \in S$) achieve exact minimal denominator $D_{r,S} = \prod_{p\in S} p^{\lceil r/(p-1)\rceil}$ and **constant coefficient norm $\|F_{r,S}\|_{\ell^1} = O_r(1)$ independent of $S$**—while exact proved lower bounds ($\operatorname{width}(F) \ge \sum(p-1)$, sparsity $\#\operatorname{supp}(F) \ge \max S$, Bernstein/Mahler wall, and $\log D_{r,S} = r\log r + O(r)$ at $S = \{p \le r\}$) show prime-$p$ legs cannot live as characteristic-0 $\mathbb{Z}[\zeta_p]$ divisors inside a single polynomial degree budget.
3. **CM Torsion, Effective Measures & Complex Surfaces:**
   Archived ERH gives polynomial CM torsion through dimension two ($2^{489765}d^{316}$ for CM abelian surfaces); CM torsion gives $h(-p)\ge p^{1/C}/C$ at $p\equiv 3\pmod 4$ (`B31`); effective Padé yields $\lvert\sqrt[3]{2}-p/q\rvert > 10^{-7}q^{-59/20}$ for all $q\ge 1$ (`B114`, Lean-verified through $q \le 10^{120}$ in `W6-L1`); and all 65,535 nonempty product-Kummer deletions have $d_{U_D}\equiv 0$ (`W6-L2`, 3,672 lines Lean).
4. **Universal Zero-Free Smooth Artin Divisor Weight & Minimal $A_5$ Obstruction:**
   Infinite convolution of uniform measures on $[0, 2^{-j}]$ gives a single smooth weight $w(u)=\psi(\log u)$ with everywhere-nonzero Mellin transform $W(s)$ on $\operatorname{Re}(s)>0$ whose $o_\rho(\sqrt{X})$ bound excludes all critical-line Artin poles; and $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ is a degree-minimal (degree 4) $A_5$ virtual character with trivial coefficient 0 that is nonnegative on every proper subgroup yet has global kernel value $-1200$.
5. **Exact Local Diophantine Machinery:**
   Bordered Schur-complement block determinant $\pi d \det J \in R$ (paying one presentation different + one shared boundary in any dimension) vs. higher-jet quadratic different blowup $d^{-n(n-1)/2}$; exact bounded-relation tangent line $K_N / T_{\mathrm{rel}}$; Evertse–Ferretti Prop. 17.5 $4^r$ + Plücker cofactor zero-discriminant hyperplane in `EffectiveSubspace.lean`; and two independent proofs of Algebraic Green–Griffiths–Lang over $\mathbb{C}$ from `BombieriLangHeights`/`BombieriLangConjecture`.

See [Attack reports](attacks/README.md) · [Strength ledger](STRENGTH_LEDGER.md) · [Specification integrity checklist](tools/spec_integrity_checklist.md)
