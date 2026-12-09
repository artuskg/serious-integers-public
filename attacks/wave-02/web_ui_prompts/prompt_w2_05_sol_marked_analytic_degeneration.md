# Stage-B Wave 2 — Sol `xhigh` Campaign 05: Marked Analytic Degeneration & Modulo-$\Delta$ / Logarithmic Kobayashi–Lang Converse (Attack #6)

**Premise (fixed):** Assume Levent Alpöge & colleague's attached 41 Lean 4 statement files (`statements_only.tar`) are mathematically sound. Pure-Mathematical Filter Rule applies.

**Launchpad (Already Solved in Wave 1 Campaign 07 — Do NOT Re-Derive!):**
1. Integral parameter duplication $J_\theta(y) = [y_0:\dots:y_M:\theta y_0:\dots:\theta y_M]$ with all-chart homogeneous boundary $H_{j,i}(Y,TY)=Y_i^{g-e}B_j(T,Y)$ resolves the logarithmic `+5` Ackermann puzzle and eliminates artificial vertical boundary components.
2. Controlled descent $\operatorname{LogGeneral}_{19} \Longrightarrow \operatorname{MarkedLogSpecial}_{21}$ matches `ack 21 (g+6)` in `BombieriLangHeights.lean`, `Hyperbolic.lean`, and `LogarithmicHyperbolic.lean`.
3. **The exact single remaining open frontier isolated by Campaign 07:**
   $$\boxed{\begin{aligned} &y \text{ violates the effective height bound},\\ &W_y \text{ is its controlled non-general-type witness}\\ &\quad\Longrightarrow\quad \sigma(y) \in \overline{\mathcal{B}(W_{y,\sigma})}^{\mathrm{Zar},\,\mathbb{Q}(\sigma\theta)}, \end{aligned}}$$
   together with the **modulo-$\Delta$ and logarithmic Kobayashi–Lang converse** (note: even granting a compact Kobayashi–Lang converse such as Qin–Tian Nov 2026, the modulo-$\Delta$ and logarithmic cases remain open geometry!).

---

## Your 4-Part Mission

### Part A — Exact Audit of `Hyperbolic.lean`, `LogarithmicHyperbolic.lean`, `BombieriLangHeights.lean`, and `LogarithmicHeights.lean`
1. Inspect the exact Lean definitions of `Special`, `Hyperbolic`, `IsDisc`, `MilnorWood`, `kobayashiDistance` / analytic bad locus, and `ack 21 (g+6)` in the attached archive.
2. Verify precisely what **modulo-$\Delta$** and **logarithmic** hyperbolicity statements actually assert (quantifiers, base field $K$, single complex embedding $\sigma : K \hookrightarrow \mathbb{C}$, boundary divisor $D$, exceptional locus $\Delta$, degree/complexity bounds).

### Part B — Attacking the Marked Analytic Degeneration Step
1. Suppose $W_y \subset X$ is a positive-dimensional subvariety of bounded degree/complexity containing $y$ that is NOT of general type (or log general type for $(W_y, D|_{W_y})$).
2. **Why could $\sigma(y)$ FAIL to lie in $\overline{\mathcal{B}(W_{y,\sigma})}^{\mathrm{Zar}}$?**
   - Test concrete geometric obstructions! For example: (i) $W_y$ is an abelian variety or rationally connected / ruled / elliptic-fibered surface (here $\mathcal{B}(W_{y,\sigma}) = W_{y,\sigma}$ automatically!), vs. (ii) $W_y$ is a **blow-up of a hyperbolic/general-type variety along a point** (still general type, so excluded!), vs. (iii) $W_y$ is a **log pair $(W, D_W)$ with $\kappa(W, D_W) < \dim W$** (e.g., $\mathbb{P}^2$ minus a nodal cubic, or a K3 surface minus an ample divisor, or an elliptic surface $S \to C$ with $\kappa(S)=1$, where the bad locus is dense in $S$ via the elliptic fibers, OR a log pair whose entire curves only cover a proper Zariski-closed locus? WAIT: can a log pair $(W, D)$ NOT of log general type have its Kobayashi/Brody bad locus NOT Zariski-dense in $W$?!).
   - **Prove or construct an explicit counterexample** to the naive claim: *"every smooth projective (or log) variety $(W, D)$ with $\bar\kappa(W \setminus D) < \dim W$ has Zariski-dense union of nonconstant entire curves (or Kobayashi-distance-0 pairs)!"*
   - Specifically test **Iitaka fibrations** $\phi : W \dashrightarrow B$ ($\dim B = \bar\kappa(W \setminus D) < \dim W$, general fiber $F$ has $\bar\kappa(F) = 0$, e.g. abelian varieties, K3 surfaces, Calabi–Yau manifolds, $\mathbb{G}_m^r$):
     - On a K3 surface $W$ (which has $\kappa = 0$!), are entire curves Zariski-dense? (Wait: Bogomolov–Tschinkel / Kobayashi / Buzzard–Lu!) What about a **Calabi–Yau 3-fold** or a **log-Calabi–Yau pair $(W, D)$**?
     - How does Alpöge's statement handle the case where $y$ lies on a **special fiber** of the Iitaka fibration (a fiber NOT covered by the generic-fiber entire curves!) — does taking the **Zariski closure** $\overline{\mathcal{B}(W_{y,\sigma})}^{\mathrm{Zar}}$ over $\mathbb{Q}(\sigma\theta)$ automatically swallow $W_y$ whenever $\mathcal{B}(W_{y,\sigma})$ is Zariski-dense, AND what happens when $W_y$ is NOT dominated by entire curves?

### Part C — Modulo-$\Delta$ and Logarithmic Kobayashi–Lang Converse (Exact Reduction vs. New Geometry)
1. Formulate the EXACT qualitative geometric lemma needed to deduce `Hyperbolic` from `Special` at $g+1$ (and `LogarithmicHyperbolic` from `LogarithmicSpecial` at $g+1$):
   - Compact modulo-$\Delta$ case: if $(X, \Delta)$ has a subvariety $W \not\subset \Delta$ not of general type, must there exist two distinct points $p, q \in W(\mathbb{C})$, not both in $\Delta$, with Kobayashi pseudodistance $d_X(p, q) = 0$?
   - Logarithmic case: if $(X, D, \Delta)$ has $W \not\subset D \cup \Delta$ not of log general type, must $W \setminus D$ contain distinct points at log-Kobayashi pseudodistance $0$ (not both in $\Delta$)?
2. **Test whether the compact case IMPLIES the modulo-$\Delta$ and logarithmic cases** (via branched covers / Kawamata covers / cyclic covers ramified along $D$! Remember: by Kawamata's covering trick, a log pair $(X, D)$ with $\bar\kappa(X \setminus D) < \dim X$ pulls back along a high-ramification finite cover $\pi : \tilde X \to X$ to a COMPACT variety $\tilde X$ — WAIT: check whether $\kappa(\tilde X) = \bar\kappa(X \setminus D)$ for a Kawamata cover with sufficiently large ramification order $m$, AND check whether Kobayashi distance on $\tilde X$ descends to log-Kobayashi distance on $X \setminus D$!! **Prove or refute this Kawamata-cover reduction cleanly!**).

### Part D — Runnable Verification Script
Deliver `verify_w2_05_marked_degeneration.py` computing explicit geometric test cases (Iitaka fibrations, Kawamata cover Kodaira-dimension arithmetic on $\mathbb{P}^2$ minus $d$ lines / smooth curves / nodal cubics, and exact Ackermann level checks `19 -> 21` against `BombieriLangHeights.lean` and `LogarithmicHyperbolic.lean`).
