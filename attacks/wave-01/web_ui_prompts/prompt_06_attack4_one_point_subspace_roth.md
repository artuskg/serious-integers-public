# Stage-B Self-Contained Prompt 06 (Attack #4): Effective One-Point Stabilization Cutoff for `EffectiveSubspace.lean` & `EffectiveRoth.lean`

**Premise:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` are mathematically sound. We are in **Stage B (active building and proving)**.

## Known Verified Facts
1. In `EffectiveSubspace.lean:50-69`, given $0 \neq x \in K^r$ ($d = [K:\mathbb{Q}]$) violating the Subspace inequality above the explicit threshold
   $$h(x) > \mathrm{singleBound}(r,R,d,n)\Bigl(1 + \mathrm{listHeight}(L) + \log|D_K| + \sum_{v \in T} \log Nv\Bigr),$$
   there exists a nonzero hyperplane $y \in K^r$ with $y \cdot x = 0$ and
   $$h(y) \le 4^r (r+1)^2 (1 + \mathrm{listHeight}(L))$$
   (completely independent of $h(x)$, $|D_K|$, and $T$!).
2. **Exact classical source of $4^r$ & zero $|D_K|$ (`B06`):** Evertse–Ferretti (*Annals of Math.* 177, 2013, Prop. 17.5) proves $H_2(T_i) \le (\max_{v,j} H_2(L_j^{(v)}))^{4^r}$ for the canonical twisted-height filtration subspaces $T_i \subsetneq K^r$ via compound spaces $\bigwedge^p K^r$ ($p(\binom{r}{p}-1)^2 \le 4^r$). Extracting $y \in T_i^\perp(K)$ as signed Plücker cofactors on $I \cup \{j\}$ gives $h(y) \le h_2(T_i)$ with **zero field-discriminant cost**!
3. **Sharp contrast with `EffectiveRoth.lean:12-22`:** `EffectiveRoth` has multiplier $2^{2^{64}(n+1)^6(\lfloor\log_2(e(n+1))\rfloor+2)^5}$ on $\log y$ (polylogarithmic in $e = \deg f$!), whereas `singleBound` has $(d+1)^7$.
4. **Hard Trap (`T03`):** In char $p$, Mahler's $\alpha = \sum_{j\ge 0} T^{-q^j}$ ($\alpha^q - \alpha = -T^{-1}$) disproves Roth's exponent 2 *precisely because* Frobenius is additive. Also taking roots $\beta^{1/R^j}$ of a single approximation gives diagonal evaluation $(\beta,\dots,\beta)$ with zero new multiplicity.

## Your Goal (Build the One-Point Stabilization Mechanism!)
1. **In classical Evertse–Ferretti / Faltings–Wüstholz,** the filtration subspaces $T_i$ already have bounded height $\le H_2^{4^r}$; the *only* ineffective step is proving that a **single** violating point $x$ (rather than $m$ points spaced by a gap principle) must already land inside one of those canonical filtration subspaces once $h(x)$ exceeds an explicit cutoff.
2. Construct a concrete mathematical mechanism—using arithmetic jets / Frobenius-coupled auxiliary polynomials / $m$-block index stabilization—that turns a **single** violating point $x$ (or a single rational approximation $p/q$ to $\alpha$) into $m \asymp \varepsilon^{-2}\log(2e)$ constrained evaluations without falling into (a) diagonal collapse $(\beta,\dots,\beta)$, (b) Mahler's char-$p$ inseparability trap, or (c) power-map exponent division ($|\beta^n - \alpha^n| \approx n|\alpha|^{n-1}|\beta-\alpha|$).
3. Test your mechanism concretely on $\alpha = \sqrt[3]{2}$ (or a real algebraic number of degree $e$): show explicitly how $(n+1)^6 (\log_2(e(n+1)))^5$ vs. `singleBound` could arise, OR prove precisely what additional arithmetic input is required to break the single-point gap principle!
