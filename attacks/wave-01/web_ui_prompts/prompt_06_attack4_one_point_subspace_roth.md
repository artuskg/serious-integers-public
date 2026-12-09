# Stage-B Campaign 06 (Attack #4 — Breaking the Gap Principle: One-Point Stabilization for `EffectiveSubspace.lean` & `EffectiveRoth.lean`)

**Premise & Ground Rules:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` (`EffectiveSubspace.lean`, `EffectiveRoth.lean`, `EffectiveRidout.lean`, `EffectiveFaltingsCosets.lean`, `FueterPolyaConjecture.lean`) are mathematically sound. We are in **Stage B (active construction & theorem proving)**. Judge every construction purely on mathematical validity and proved obstructions. Deliver complete proofs, concrete worked examples, runnable Python/SymPy checks, and a Lean 4 theorem blueprint in one comprehensive response.

---

## Verified Forensic & Mathematical Anchors
1. **`EffectiveSubspace.lean:50-69` (`B06`):** For $0 \neq x \in K^r$ ($d = [K:\mathbb{Q}]$) violating the Subspace product inequality above
   $$h(x) > \mathrm{singleBound}(r,R,d,n)\Bigl(1 + \mathrm{listHeight}(L) + \log|D_K| + \sum_{v \in T} \log Nv\Bigr),$$
   there exists a nonzero hyperplane $y \in K^r$ with $y \cdot x = 0$ and $h(y) \le 4^r(r+1)^2(1 + \mathrm{listHeight}(L))$ (independent of $h(x), |D_K|, T$).
   - **Exact classical match for $4^r$ & zero $|D_K|$:** Evertse–Ferretti (*Annals of Math.* 177, 2013, Prop. 17.5) bounds the canonical filtration subspaces by $H_2(T_i) \le (\max H_2(L_j^{(v)}))^{4^r}$ via compound spaces $\bigwedge^p K^r$ ($p(\binom{r}{p}-1)^2 \le 4^r$); signed Plücker cofactors give $h(y) \le h_2(T_i)$ with **zero** discriminant cost!
   - **The exact missing classical ingredient:** Proving that a **single** violating point $x$ above an explicit cutoff must already lie in one of those canonical filtration subspaces (without needing $m$ independent large solutions spaced by a gap principle!).
2. **`EffectiveRoth.lean:12-22`:** Multiplier on $\log y$ is $2^{2^{64}(n+1)^6(\lfloor\log_2(e(n+1))\rfloor+2)^5}$ — **polylogarithmic in $e = \deg f$** (whereas `singleBound` has $(d+1)^7$!).
3. **Root constant chain (`EffectiveFaltingsCosets.lean:322-386`, `FueterPolyaConjecture.lean:46-95`):**
   `constantZero = constantH (constantC (constantM comparisonConstantDiagonal auxiliaryConstant))` has exact tower split `3 + 1 + 2 = 6` (`constantSizeC` = $2^{2^{2^{k+4}}}$, `comparisonConstantDiagonal k` = single-exp in $16k^8\log_2(2k^2)$, `auxiliaryConstant m` = $2^{2^{10^5(m+1)}}$), feeding `FueterPolyaConjecture` via Schmidt's exterior powers $\binom{n}{k}$ (`tower 9`) and `vojtaConst` via 7 `jump`s.
4. **Hard traps (`T03`, `T06`, `T07`):**
   - Mahler's char-$p$ Roth counterexample $\alpha = \sum T^{-q^j}$ ($\alpha^q - \alpha = -T^{-1}$) proves naive additive Frobenius breaks Roth!
   - Taking root towers $\beta^{1/R^j}$ collapses to diagonal evaluation $(\beta,\dots,\beta)$ with zero new multiplicity.
   - Power maps divide the approximation exponent ($|\beta^n - \alpha^n| \approx n|\alpha|^{n-1}|\beta-\alpha|$).

---

## Ambitious Four-Part Deliverable (Attack All Four Thoroughly!)

### Part 1 — Constructing a One-Point Companion / Index-Stabilization Mechanism
Design the sharpest concrete mathematical mechanism that extracts $m \asymp \varepsilon^{-2}\log(2e)$ independent constraints (or forces membership in Evertse–Ferretti's canonical filtration $T_i$) from a **single** violating point $x \in K^r$ (or single rational approximation $p/q$ to $\alpha \in \mathbb{R}$):
- Compare directly: (a) **char-0 function-field Osgood–Schmidt–Wang differential Roth** (where derivatives of ONE solution give the Wronskian nonvanishing!) lifted via bounded-relation arithmetic jets / Frobenius-coupled evaluations; (b) **one-point weight stabilization** selecting Evertse–Ferretti weights directly from the single point $x$ and showing the Roth/Faltings Product Theorem zero estimate triggers without a second point; and (c) **how `comparisonConstantDiagonal` ($16 k^8 \log k$, $b=k^2$) + `auxiliaryConstant` ($2^{2^{10^5(m+1)}}$) assemble inside `constantZero`!**

### Part 2 — Worked Concrete Test on $\alpha = \sqrt[3]{2}$ (Effective Roth) and Rank-3 Subspace
Test your mechanism explicitly on a single hypothetical exceptional rational approximation $p/q$ to $\alpha = \sqrt[3]{2}$ (with $|\sqrt[3]{2} - p/q| < q^{-(2+\varepsilon)}$) and on a rank-3 Subspace instance $x \in \mathbb{Q}^3$:
- Track the exact auxiliary polynomial degrees, Siegel-lemma coefficient heights, differential/Frobenius vanishing order, and where the **exact nonvanishing / zero-estimate step** must intervene to kill the single point!
- Explain concretely how the $(n+1)^6 (\log_2(e(n+1)))^5$ exponent in `EffectiveRoth` (where $m \asymp \varepsilon^{-2}\log e \implies m^3 \log^2 e \asymp \varepsilon^{-6}\log^5 e$) arises and why `singleBound` instead pays $(d+1)^7$.

### Part 3 — Clearing Mahler's Trap (`T03`) & Pinpointing the Exact Missing Lemma
- Explicitly test your mechanism on Mahler's char-$p$ series $\alpha = \sum T^{-q^j} \in \mathbb{F}_p((T^{-1}))$ and show *which exact step fails in characteristic $p$* (as it MUST for any valid proof of Roth!).
- Isolate the single sharpest unproved lemma (with exact hypotheses & conclusion) separating your construction from an unconditional proof of `EffectiveRoth` / `EffectiveSubspace`.

### Part 4 — Runnable Python/SymPy Verification Script & Lean 4 Target Interface
Provide runnable Python/SymPy code testing your concrete $\sqrt[3]{2}$ / rank-3 filtration / Plücker cofactor / Mahler-failure checks, plus a Lean 4 signature for the one-point stabilization lemma.
