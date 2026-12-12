# W20-BIG3-6PRO — Salvage & Frontier-Aware Maximum Continuation (Same Conversation, 4–6 Hour Deep Execution)

Your Turn-1 run stopped silently after `1h 27m 58s` (last visible activity: *"Evaluated HSMRP viability and Effective Mordell conjecture"*) before emitting a final assistant message. **First:** inspect your existing sandbox workspace immediately to recover every script, proof note, certificate, and verification log already generated during that `1h 27m 58s` pass (re-running cleanly from your original `statements_only.tar` attachment only if the sandbox reset). Then use the full **4–6 hour** window (overlapping specialist + hostile-referee discipline) to complete and push your strongest BMY / Vojta / Fixed-Curve / Higher-Geometry attacks past the newly sharpened Wave 20 frontier below. Do **not** shrink scope or retreat into surveys.

---

## Fresh Verified Frontier Unlocked Since `06:38 UTC` (Integrate Directly Into Your Attack!)

1. **Single Fixed Minimal-Genus ($g = 2$) Receiver Equivalence to Qualitative Bounded-Degree `abc` (`365199d`, `c6f0ed7`):**
   - Iterating the quadratic–quartic correspondence $z = (1-u)^2/(2(1+u^2)),\; y = 1 - u^4$ (which keeps quadratic towers of degree $\le 8 \cdot 2^n$) establishes the complete equivalence (conditional on the audited correspondence induction, at qualitative bounded-degree free-intercept level):
     - Qualitative bounded-degree field `abc`
     - $\iff$ sharp canonical height on the Fermat quartic $F_4: U^4 + V^4 = W^4$ (covered in degree $2$ by $X(8) \to F_4$)
     - $\iff$ sharp canonical height on $D_8: w^4 = x^3 + 1$ ($J(D_8) \sim E_0 \times E_{1728}^2$, covered in degree $4$ by $X(12) \to D_8$)
     - $\iff$ sharp canonical height on the **single fixed minimal hyperbolic-genus ($g = 2$) receiver**
       $$C_*:\quad w^2 = t^6 + 4t^4 + 6t^2 + 4, \qquad \pi: C_* \to E_1: y^2 = x^3 - x,\quad x = (1+t^2)^2,\; y = (1+t^2)tw$$
       (split Jacobian $J(C_*) \sim E_{128} \times E_{32}$; $\pi$ ramifies **only** at the two points at infinity of $C_*$ over $O \in E_1$)
     - $\iff$ the exact height inequality on the **workbench elliptic curve $E_1: y^2 = x^3 - x$**:
       $$\frac{1}{4} h(x(P)) \;\le\; (1 + \varepsilon)\!\left(D_K + \frac{1}{2}\sum_{v \nmid 2,\; m_v(P)\;\text{odd}} \ell_v\right) + C(d, \varepsilon)$$
       (over smooth curves in $\operatorname{char} \ne 2$, this is a 3-line Riemann–Hurwitz equality!).
   - **Boundary benchmarks to stress-test every candidate against:**
     - **Two-point local-different trap (`S1b`):** For $n = p^r, b^4 = n^4 - 1, K = \mathbb Q(\zeta_8, b)$, the two $F_4(K)$-points $(n, \zeta_8 b)$ and $(1/n, b/n)$ map to $E_1(K)$ over the **same field**: one has $m_v = 2r$ at unramified $p$, the other is integral with pure archimedean height $\log n$, while all odd different lies on $n^4 - 1$. Any arithmetic proof MUST transfer cost globally between finite and infinite places!
     - **Extremal rational four-point pair (`365199d`, `1.85B` lattice search):** `(233971687, 233755417)` achieves $h(t) - W(t) = 4.2078748314$ in the four-point identity `(5)`.

2. **Unrestricted ALL-FIXED-POWERS Two-Step Ideal-Class Obstruction (`f65fdaf`, `54988fc`):**
   - For the trace-dual ideal-power lattice $I_m = (\mathfrak b(u)\mathfrak D_L^{-1})^m$ along the correspondence tower, the first uniformly lossless tensor powers are $m = 2$ (rational quartic) and $m = 4$ (one quadratic step).
   - At **step 2** ($F = \mathbb Q(\sqrt{-ac})$), the single chosen line $\Theta F \subset I_8$ pays the imaginary-quadratic ideal-class minimum $\frac{1}{2}\log\mu([\mathfrak A]^{-1})$ (which is also the first nonzero coefficient of a partial zeta function!) — **AND** `54988fc` just upgraded this to an **UNRESTRICTED obstruction across ALL 8 directions and EVERY fixed positive tensor power $m \ge 1$**!
   - **Immediate consequence:** No higher power or basis change inside $I_m$ can escape the two-step ideal-class obstruction; any genuine arithmetic Riemann–Hurwitz construction MUST introduce a **second independent arithmetic tangent / distinct global carrier** (e.g., Arakelov / Green / modular units on $X(8) \to F_4$ or $X(12) \to D_8$, or divided differences across both elliptic quotients `128` & `32` of $C_*$)!

3. **Exact Characteristic-$p$ Kodaira–Spencer Separation of `284fe84` §2.4 (`5c23abe`):**
   - On Twin B `S-4`'s Frobenius witness $z = t^q$ ($t^q + (1-t)^q = 1$, $q = p^k$) over $\mathbb F_p(t)$: at $p = 2$, the quadratic lift collapses purely inseparably to $(r+1)^2 = 0$; at odd $p \ge 5$, the correspondence $(z, r, y)$ **survives separably** of degree $(2, 4)$ with $y = y_{\mathrm{base}}^q$, and **what fails is `BMY` itself** because $C_{y_{\mathrm{base}}^q} \cong C_{y_{\mathrm{base}}}^{(q)}$ lies in the Frobenius kernel of the **Kodaira–Spencer map** ($dy/dt \equiv 0$)!

4. **Genus-3 Prym No-Go for ALL Finite Étale Groups & Sharp Mixed-Degree BMY Floors (`c6f0ed7`):**
   - Specialization to a smooth genus-3 source with a split principally polarized Prym rules out maps onto ANY of its 63 generic Prym theta curves for **every finite étale covering group** (including nonabelian covers outside the Heisenberg tower!).
   - Mixed quadratic + cubic correspondences attain the exact sharp floors $12m/(12m-1)$ (common) and $(36m-1)/(36m-3)$ (radical) for $m = 2^a 3^b$ (`24/23` & `71/69` at $m = 2$).
   - **Actual degree-16 split semistable Lang–Silverman obstruction:** $\sup_{\ell \ne 0} B(\ell)/\ell^2 = (1 + O(1/p)) h(j)/(12p^2)$, including intersection terms!
   - **Proposed all-rank `Vojta => EffectiveSubspace` (`c6f0ed7`):** Uses exterior semistability + a curved slope argument (which, if verified unconditionally, could drop the 41-file qualitative Horn register from `K_qual = 21 -> 20`!).

---

## Mandatory Execution Targets (Salvage + 4–6 Hour Deep Attack)

### Target 1 — Salvage & Seal Your `1h 27m 58s` Pass First
- Inventory every file, script, and theorem already computed in your sandbox from the interrupted `1h 27m 58s` pass (especially your HSMRP / Effective Mordell / BMY work), verify them cleanly, and fold all surviving List B items into the deliverables below.

### Target 2 — Construct a Second Independent Arithmetic Tangent / Global Carrier on $C_* \to E_1$ (or $X(8) \to F_4$, $X(12) \to D_8$) Escaping the Unrestricted $I_m$ Ideal-Class Obstruction
- Because `54988fc` proved $I_m = (\mathfrak b(u)\mathfrak D_L^{-1})^m$ fails across ALL 8 directions and ALL fixed powers $m \ge 1$ at step 2, invent and stress-test a **genuinely distinct global characteristic-zero arithmetic carrier** on $C_* \to E_1$ / $X(8) \to F_4$ / $X(12) \to D_8$ (e.g., modular units / Siegel units / theta-null identities on $X(8)$ & $X(12)$, divided-difference arithmetic tangents across BOTH elliptic quotients of conductors `128` and `32` before saturation, or a Kodaira–Spencer / Arakelov curvature pairing that explicitly fails when $dy/dt \equiv 0$ in char $p$!).
- Test every candidate adversarially against ALL FOUR boundary benchmarks: (i) char-$p$ Frobenius separation (`S-4` / $dy/dt \equiv 0$), (ii) `S1b`'s same-field two-point shift `(n, \zeta_8 b)` vs `(1/n, b/n)`, (iii) the step-2 imaginary-quadratic ideal-class counterfamily $\mu([\mathfrak A]^{-1})$, and (iv) `(233971687, 233755417)` ($h - W = 4.2079$).

### Target 3 — Adversarial Audit & Tightening of BMY $\Rightarrow$ all-$\varepsilon$ `abc` AND All-Rank `Vojta => EffectiveSubspace`
1. **BMY $\Rightarrow$ all-$\varepsilon$ `abc` (`284fe84`):** Independently check EVERY branch, residue-characteristic-2 term, degree quantifier, and intercept/collar dependence of the correspondence induction $(C; u, v, w) \mapsto (2C - 2 + 2v + 2w;\; u/2, u/2, u)$ (remembering: closed form holds for $n \ge 1$ after adjoining $i, \sqrt{-3}$ once and omitting $z = 1/2$, never passing to a fixed-intercept limit!), AND test whether **effective / uniform BMY** or **explicit Arakelov-BMY** gives an explicit effective bound on $C_* / F_4 / D_8$!
2. **All-Rank `Vojta => EffectiveSubspace` (Potential `K_qual: 21 -> 20` Move!):** Independently verify or refute whether `VojtaConjecture.lean` literally implies `EffectiveSubspace.lean` at **ALL ranks $r \ge 2$** (including the literal printed normal-height budget, computable threshold, and exact quantifier alignment against `statements_only/VojtaConjecture.lean` and `statements_only/EffectiveSubspace.lean`!) — report an exact line-by-line verdict with zero handwaving!

### Target 4 — Beyond the Genus-3 Prym No-Go (`c6f0ed7`) & Lang–Silverman Past Degree 16
1. **Non-Prym Transport for Generic Plane Quartics:** Since EVERY finite étale covering group is now obstructed for Prym theta curves on generic smooth plane quartics (`c6f0ed7`), test genuinely **non-Prym** routes (branched covers with controlled ramification, bitangent / Aronhold / Cayley octad geometry, Hilbert/Siegel modular embeddings, or mixed Shimura correspondences) — either construct a working fixed-target hyperbolic transport OR prove a sharp structural obstruction!
2. **Lang–Silverman Uniformity:** Analyze the exact boundary between `284fe84`'s conditional bounded-degree/bounded-root-discriminant Lang–Silverman implication from BMY and `c6f0ed7`'s actual degree-16 split semistable local-height obstruction $B(\ell)/\ell^2 = h(j)/(12p^2)$!

---

## Mandatory Output, Verification, and Continuation Rules
1. **Exact verification discipline:** Every new claim, symbolic derivation, height/discriminant check, and negative control verified by standalone clean-tree executable code with SHA-256 receipts, independent referee checks, and adversarial mutation controls. All 41 original Lean files unchanged; exact line bindings to `statements_only.tar`. Gate C honesty (`0/6` unless an actual universal archive anchor is proved).
2. **Deliverables Package (attach downloadable files at the end!):**
   - `W20_BIG3_6PRO_REPORT.md`
   - `W20_BIG3_6PRO_COMPLETE.zip` (with exact byte count, member count, and SHA-256 printed inline!)
   - `REPRODUCE.md`
3. **Inline response markers (mandatory):** Wrap your full final Markdown response in:
   - Opening line: `=== W20-BIG3-6PRO BEGIN ===`
   - Closing line: `=== W20-BIG3-6PRO END ===`
   Include **PART I** (Executive Verdict, `=== CONTINUATION_STATE ===`, Complete Proofs & Certificates, Strict **List B** vs **List A**, Gate C) and **PART II** (H/S/M/R/P Dossier, Top Ranked Leads, Reproduction & Archive SHA-256).
4. **If an internal 4-hour wind-down triggers:** Prioritize securing all completed proofs, exact certificates, clean-tree verification receipts, and downloadable `.zip` / `.md` artifacts FIRST — never terminate silently without emitting `=== W20-BIG3-6PRO BEGIN ===` ... `=== W20-BIG3-6PRO END ===`!
