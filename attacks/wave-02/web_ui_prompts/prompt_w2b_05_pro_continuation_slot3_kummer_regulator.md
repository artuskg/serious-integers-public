# Stage-B Wave 2B — Pro Continuation #1 (Wave 1 Slot 3): Actual Marked Kummer Classes, Real Regulator Survival, and the Crystalline Valuation Coordinate

**Continuation context:** You already have `statements_only.tar` and `campaign03_exact_checks.py` in this session (where you established the stronger $\mu h$ signed-norm detector obstruction, the exact linear/quadratic `RA23` regulator criterion, the $2m$ dyadic derivation, and the crystalline Kummer construction removing the selected local pole). Do NOT re-derive Turn 1.

**Depth mandate (do NOT stop early):** Push straight through to a complete proof, exact construction, or sharp proved impossibility theorem, backed by an updated exact Python/SymPy script (`verify_w2b_05_kummer_regulator.py`) and Lean 4 interface.

---

## 1. New Verified Launchpad From Our Parallel Wave 1B / Wiki v3 Audit

1. **Complementary `RA23` killers (Astra + Carbon + Fable):**
   - Astra proved that assigning $(4, 31, 22, 211) \mapsto (72, 84, 89, 0)$ on the weight-4 Kummer top quotient gives the **unique** (up to scale on pair-supported monomials) integral Galois-equivariant map $\tau$ killing `RA23` triple curvature ($\tau_*(S_{01}+S_{12}+S_{20})=0$) while retaining nonzero marked endpoint regulator determinant $72\,w(t_i) \neq 0$ (Smith factors $1, 19$).
   - Carbon proved that the 3-step nilpotent quotient $Q_{\wedge^2}$ kills `RA23` while preserving grade-1 $r$ with zero carrying loss.
   - Fable proved $\tau$ and $Q_{\wedge^2}$ are strictly complementary (no curvature-free rank-2 object carries both).
   - Astra's audit of your Turn 1 also confirmed that the symmetric three-label model has **minimum dual-lattice index $3$**.
2. **Zero-waste Frey–Hecke benchmark (Fable Front 2):**
   - For primitive triples with $16 \mid abc$, Fable showed that all $\mathbb{P}^1$ degree-0 detector walls are waste rather than obstruction: the saturated Frey–Hecke carrier achieves exact budget $\Delta(y) = \log(c/\operatorname{rad}(abc))$ with zero $\log(bc)$ penalty, reducing `abc` $\iff$ Attack #2 $\iff$ **`Axiom D`** ($m_f \le C_\varepsilon N^{2+\varepsilon}$, denominator of the Hecke idempotent $e_f$).
3. **The Exact Remaining Question in Your Turn 1 Crystalline Kummer Construction:**
   - Your crystalline Kummer construction escaped the rational-scalar detector obstruction and removed the selected local pole, **but its logarithmic projection omitted a valuation coordinate of height-sized magnitude** and did not yet supply a global volume bound on the **actual marked Kummer cohomology classes** $\omega_i$ and their **real regulator**!

---

## 2. Your 4-Part Deep Continuation Mission

### Part A — Lifting From the Toy 3-Label Model to the Actual Marked Kummer Classes $\omega_i$
1. Work directly on the **actual marked Kummer cohomology classes** $\omega_0, \omega_1, \omega_2$ (for a primitive triple $a + b = c$, $y = a/c$ on $(\mathbb{P}^1_{\mathbb{Z}}, \{0, 1, \infty\})$) and Astra's exact map $\tau : (4,31,22,211) \mapsto (72,84,89,0)$ (and your Turn 1 quadratic regulator kernel-in-radical criterion).
2. Compute explicitly BOTH:
   - the **finite-place integral lattice** (exact Smith normal form / dual-lattice index, checking whether the minimum index $3$ of the 3-label model stays bounded or grows with $v_p(abc)$!), AND
   - the **archimedean / real regulator determinant** of the pushed marked classes on the explicit families $y_N = (N^2-1)/N^2$ ($N = 16, 32, 54, 64$) and the balanced family $(p^n, 6p^n+1, 7p^n+1)$!

### Part B — Closing or Proving Sharp Impossibility on the Missing Crystalline Valuation Coordinate
1. In your Turn 1 crystalline Kummer model, you proved that the logarithmic projection omits a valuation coordinate of height-sized magnitude ($\asymp h$).
2. **Test every algebraically coherent way to recover that omitted valuation coordinate WITHOUT re-entering the rational-scalar $\mu h$ obstruction:**
   - **Route 1 (Syntomic / Prismatic $\varphi$-Frobenius Comparison):** Using actual syntomic / prismatic cohomology ($R\Gamma_{\mathrm{syn}}(\mathcal{X}, \mathbb{Z}_p(r))$ with Frobenius $\varphi$ and Nygaard filtration — Pure-Mathematical Filter Rule applies: full $p$-adic Hodge / prismatic / syntomic machinery is 100% allowed!), does the syntomic regulator $\mathrm{reg}_{\mathrm{syn}}$ paired with the archimedean Deligne–Beilinson regulator recover the missing valuation coordinate while preserving a sublinear ($\varepsilon h$) global Arakelov degree?
   - **Route 2 (Quadratic / Symmetric-Power Regulator Paired with $\tau$):** Using your Turn 1 quadratic-regulator criterion ($\mathrm{curv} \subset \operatorname{rad}(Q)$), construct an explicit non-degenerate bilinear/quadratic regulator on the marked Kummer classes surviving $\tau_*$ and compute its exact global adelic budget on $y_N$ and $(p^n, 6p^n+1, 7p^n+1)$!
   - **Prove a sharp dichotomy:** Either exhibit a coherent syntomic/crystalline or quadratic-regulator construction whose global budget genuinely beats the $\mu h$ / $\log(bc)$ wall, OR prove an exact **Crystalline Valuation-Loss Theorem** showing that ANY syntomic/crystalline regulator on $(\mathbb{P}^1, \{0,1,\infty\})$ that omits a global automorphic/Hecke-type carrier (`Axiom D`!) must lose $\Omega(h)$ at either the omitted valuation coordinate or the archimedean regulator!

### Part C — Bridge Between Crystalline Kummer Regulators and Fable's `Axiom D` ($m_f$)
1. For a Frey curve $E_y$ ($16 \mid abc$), compare the syntomic/Kummer regulator lattice on $(\mathbb{P}^1, \{0,1,\infty\})$ directly against the $p$-adic period / modular-symbol lattice $H_1(X_0(N), \mathbb{Z})[f]$ whose covolume is $m_f$!
2. Does the missing height-sized valuation coordinate in your Turn 1 crystalline Kummer construction correspond precisely to $\log m_f - 2\log N$, or to a different invariant? Prove the exact relationship!

### Part D — Runnable Verification Script & Lean 4 Blueprint
Deliver `verify_w2b_05_kummer_regulator.py` (exact SymPy/Python checks on $y_{16}, y_{32}, y_{54}, y_{64}$ and balanced triples) and a clean Lean 4 specification `CrystallineKummerRegulator.lean`.
