# Stage-B Campaign 03 (Front 2B — Deep Pure-Math Attack on Syntomic/Prismatic `F0.5c-C` & Relative-Addition / Scholze *Gestalten* `F0.5c-E`)

**Premise & Ground Rules:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` are mathematically sound. We are in **Stage B (active construction & theorem proving)**. **CRITICAL RULE:** Do **NOT** reject or down-weight heavy $p$-adic Hodge theory, prismatic/syntomic cohomology, Bannai–Kings elliptic polylogarithms, or Scholze–Stefanich 6-functor *Gestalten* because of Mathlib coverage or formalization timeline! Judge them **strictly on mathematical validity, exact obstructions, and constructive escapes**. Deliver complete derivations, explicit counterexamples or constructions, and runnable Python/SymPy checks in one thorough response.

---

## Exact Frontier of Both High-Powered Tracks
1. **Syntomic / Prismatic Exterior Determinant Track (`F0.5c-C`):**
   - Produces modified relative exterior lines $J_k$ with $\frac{1}{w}\log\operatorname{covol}(J_k) = \log R_* - h + o(h)$ and $w$ exponentially short vectors on the large-deficit locus $\mathcal{D}_\varepsilon$.
   - **Proved mathematical obstructions so far:**
     - (`CB22–23`): Any *fixed* rational scalar detector $L = \mathcal{O}(\{0\}) \to \mathcal{O}_X^N$ suffers linear finite-place pole loss $\ge mh - O(1)$ on balanced triples (`c_raw = 7p^n + 1`).
     - (`C13/AP56`): On $a = N^{k+1}, b = a+1, c = 2a+1$ with selected primes, forward directional moments incur cost $\ge \frac{k}{k+1}h - O_k(1)$.
     - Missing an independent lower volume bound on the exact same lattice $J_k$!
2. **Relative Addition Geometry / Scholze *Gestalten* Track (`F0.5c-E`):**
   - Varies compatible addition on a fixed metrized multiplicative monoid (Scholze MO 508398 / *Gestalten* Lecture XIII).
   - **Proved mathematical obstructions so far:**
     - (`RA2`): Unbounded dyadic discrepancy $2v_2(1+w)$ on $(2, 2^m-1, 2^m+1)$ (dyadic depth 1, derivative valuation $2m$).
     - (`RA3`): Local transport $f_s(x) = x\exp(s\log_p x)$ is a strict coboundary of $x\log x$.
     - (`RA23`): Pairwise relative modifications have a **nonzero rational $H^1$ triple curvature class** $c_{12} + c_{23} + c_{31} \neq 0$ whose three pair-supported mixed components are detected separately—so no chain homotopy in the same coefficients kills it.

---

## Ambitious Four-Part Deliverable (Attack All Four Thoroughly!)

### Part 1 — Escaping `CB22–23` & Supplying an Independent Lower Volume Bound in Syntomic / Prismatic Theory
Can a **non-fixed, twist-indexed, or crystalline/prismatic Frobenius-eigenline detector** (e.g., varying across a finite family of syntomic/prismatic twists $\xi$ or using Nygaard-filtered / $B_{\mathrm{cris}}$-compatible comparison maps paired with a Nov-2026-GRH-style multi-twist Gram ratio $Z(1)/Z(\xi_\iota)$) avoid `CB22–23`'s linear pole loss on balanced triples $c = 7p^n + 1$ AND supply an independent lower volume bound on $J_k$?
- Write down the **exact** proposed prismatic/syntomic detector and trace its finite-place valuations and archimedean norms explicitly on $a+b=c$ with $c = 7p^n + 1$ and $a = N^{k+1}, b = a+1, c = 2a+1$.
- Either prove it escapes `CB22–23` & `C13/AP56` (pinpointing the exact remaining global theorem) **OR prove a broadened no-go theorem** extending `CB22–23` to twist-indexed / crystalline detectors!

### Part 2 — Escaping `RA23` Triple Curvature & `RA2` Dyadic Blowup in Relative Addition / *Gestalten*
Analyze whether passing to:
1. A **descended terminal observable** $\tau$ annihilating $c_{12} + c_{23} + c_{31}$ on the simplicial nerve $X_\bullet = \operatorname{Ner}(X \to \mathrm{Mon})$,
2. A **new coefficient system** (e.g. non-abelian / quadratic / Massey-product / logarithmic de Rham-Witt coefficients) where the triple cocycle becomes a coboundary, OR
3. A **geometrically supplied anomaly-cancelling tensor factor**
can kill `RA23` **while provably retaining the height regulator** (avoiding the trivial trap where $\det V \simeq \det A \otimes \det B$ kills both extension class and regulator!).
- Give an explicit matrix/cohomological model (with exact SymPy check!) testing whether killing $c_{12}+c_{23}+c_{31}$ forces the regulator to vanish, AND analyze whether $(2, 2^m-1, 2^m+1)$'s $2m$ dyadic discrepancy is an artifact of the $p$-adic logarithm chart or an intrinsic obstruction to relative addition.

### Part 3 — Unified Bridge: Syntomic/Prismatic vs. *Gestalten* vs. Elementary Stepanov
Compare the mathematical strength of `F0.5c-C` (prismatic/syntomic) and `F0.5c-E` (*Gestalten*) directly against `statements_only.tar`'s hardest outputs (`VojtaConjecture.lean` slope 1 in arbitrary dimension $n$, `EffectiveSubspace.lean` 1-point cutoff, and `ArtinHolomorphy.lean` non-abelian critical-line sign). Which single mathematical mechanism (if proved) would unify both the Diophantine and Artin branches?

### Part 4 — Standalone Python/SymPy Exact Check
Include a clean, runnable Python/SymPy script testing your Part 1 detector on balanced triples ($7p^n+1$) and your Part 2 cohomological/holonomy quotient model on $c_{12}+c_{23}+c_{31}$ and $(2, 2^m-1, 2^m+1)$.
