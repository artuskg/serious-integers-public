# Stage-B Wave 2B — Sol `xhigh` Campaign 06 (PLAN Local Brief #1): Isolating the Dyadic Denominator $v_2(m_f)$ of the Frey Branch $(A^2-1, 1, A^2)$

**Premise (fixed):** Assume Levent Alpöge & colleague's attached 41 Lean 4 statement files (`statements_only.tar`) are mathematically sound. Pure-Mathematical Filter Rule applies.

## Launchpad & Exact Controls (Wiki v3 `B21` & `12-stage-b-plan-review.md`)
1. On primitive rational triples with $16 \mid abc$, Fable proved that the saturated Frey–Hecke carrier has zero-waste budget $\Delta(y) = \log(c/\operatorname{rad}(abc))$, making `abc` equivalent to **`Axiom D`**: $m_f \le C_\varepsilon N^{2+\varepsilon}$, where $m_f$ is the modular degree = exact denominator of the Hecke idempotent $e_f$ on $H_1(X_0(N),\mathbb{Z})$.
2. **Empirical 2-adic fingerprint on $(A^2-1, 1, A^2)$ ($y_A = 1 - A^{-2}$):**
   - $A = 16$ ($N = 510$): $m_f = 2^7 = 128$ (exact quotient $(\mathbb{Z}/128)^2$ — **Positive Control!**)
   - $A = 32$ ($N = 2046$): $m_f = 2^9 \cdot 3$
   - $A = 64$ ($N = 2730$): $m_f = 2^{13}$
   - Odd part stays $\le 11$ across all measured $y_A$, while the 2-part climbs to $2^{13}$ at the residually reducible prime $2$!
3. **CRITICAL NEGATIVE CONTROL (Caught by Wiki v3 Curator):**
   - At level $N = 42$ (triple $(63, 1, 64)$, $D = 6$), the naive blanket contact-product stripping formula gives $c_2 c_3 = 4 \cdot 4 = 16$ while $m_f = 4$ — their quotient $4/16$ is NOT even an integer! Do NOT assume blanket $m_{f,1}/m_{f,D} = \prod_{p\mid D} c_p$; track the **optimal quotient**, admissibility of $M = N/D$, and exact local Tamagawa/component-group corrections at EVERY prime including $2$!
   - Keep the parameter $A = 2^k$ strictly distinct from the conductor $N$, whose odd part is $\operatorname{rad}_{\mathrm{odd}}(A^2 - 1)$!

## Your 4-Part Mission
1. **Exact Intermediate-Projection Index Decomposition ($A = 8, 16, 32, 64$ and $A = 128$ if feasible, plus $N = 42$):**
   - Write an exact modular-symbol Python/SymPy script (`verify_w2b_06_dyadic_frey.py`) extracting integral bases of $H_1(X_0(N), \mathbb{Z})$ (primal and dual), the newform eigenspace, the oldform subspace, and the 2-saturated lattice!
   - Measure the EXACT 2-adic index lost at each stage:
     (a) **Oldforms** (degeneracy maps from proper divisors of $N$ — note $N$ is squarefree for $A \ge 8$ since $16 \mid A^2$!),
     (b) **Newform-to-newform congruences** (congruence number $r_f$ vs. modular degree $m_f$, Agashe–Ribet–Stein / Eisenstein congruences at $p=2$),
     (c) **2-saturation / Manin constant / component groups**!
   - Reproduce the Positive Control at $A = 16$ (quotient $(\mathbb{Z}/128)^2$, denominator $128$) AND completely explain the Negative Control at $N = 42$ ($(63, 1, 64)$, $D = 6$, $m_f = 4$)!
2. **Prove Sharp Bounds on $v_2(m_f)$ for $(A^2-1, 1, A^2)$ ($A = 2^k$):**
   - Derive an explicit upper bound (and lower bound!) on $v_2(m_f)$ separating oldform, newform-congruence, and 2-saturation contributions on $(2^{2k}-1, 1, 2^{2k})$ (or an explicit infinite subfamily such as $A = 2^k$ where $2^k \pm 1$ have controlled prime factors!).
   - Goal: EITHER prove an explicit unconditional bound $v_2(m_f)\log 2 \le C_1 \log N + C_0$ on an infinite subfamily of $(A^2-1, 1, A^2)$ (recording the remaining odd part explicitly!), OR identify two specified integral models with identical local data and provably different 2-adic exponents!
3. **Exact Ribet–Takahashi / Shimura-Curve Stripping Correction Formula:**
   - Replace the broken blanket formula with the **EXACT** Ribet–Takahashi / multiplicity-one Shimura-curve ratio $m_{f,1} / m_{f,D}$ (including the exact Tamagawa-number / optimal-quotient / 2-adic corrections!), verify it on $N = 42, 510, 2046, 2730$, and determine how much of $v_2(m_f)$ survives optimal Shimura stripping!
4. **Deliverable:** Runnable `verify_w2b_06_dyadic_frey.py` certifying every exact quotient, Smith normal form, and control case.
