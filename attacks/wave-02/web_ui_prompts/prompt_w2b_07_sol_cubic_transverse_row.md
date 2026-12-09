# Stage-B Wave 2B — Sol `xhigh` Campaign 07 (PLAN Local Brief #2): Transverse Cubic Row at $\theta^3 = 2$ (`(2,1)` & `(92,73)`) vs. Bounded-Class Obstruction

**Premise (fixed):** Assume Levent Alpöge & colleague's attached 41 Lean 4 statement files (`statements_only.tar`) are mathematically sound. Pure-Mathematical Filter Rule applies.

## Launchpad & Exact Controls (Wiki v3 `B14`–`B18` & `12-stage-b-plan-review.md`)
1. **Horizontal vs. Vertical (`Proposition H` & `Theorem W`, Fable):**
   - Dropping closed-point vertical ideal powers $I_p^{3k}$ and keeping only horizontal valuations drops the archimedean norm from exponential ($\ge 1.12\times 10^{10}$ at $k=20$) to linear $O(k)$ (`556` at $k=20$).
   - `Theorem W`: in any char-0 valued field, $v(t^n - \mu^n) = \min_{d \mid n} (v(d) + (n/d) s^*)$, capping pure $n$-th powers to $\log n$ gain per unit degree.
2. **Cubic Close-Point Prime-109 Retention (Campaign 01 + Astra Audit):**
   - Fix $\theta = \sqrt[3]{2}$ ($\theta^3 = 2$) and the close rational approximation $(92, 73)$ ($92/73 \approx 1.260274$ vs. $\sqrt[3]{2} \approx 1.259921$; note $92^3 - 2\cdot 73^3 = 778688 - 778034 = 654 = 2 \cdot 3 \cdot 109$!!).
   - At $(92, 73)$, EVERY nonzero invariant subquotient of the integral four-ghost lattice retains prime $109$, and every integral compression of rank $r > 4$ retains at least $r - 4$ factors of $109$!
   - Also recall from `EffectiveRoth.lean:12-20` that the actual Roth cutoff is NOT Ackermann, it is $2^{2^{64}(n+1)^6(\lfloor \log_2(d(n+1))\rfloor + 2)^5}$ times the coefficient-height factor in the inequality on $\log y$.
3. **Campaign 06's Exact Three-Way Liouville-$e$ Barrier:**
   - Formal differentiation, homogeneous weighted certificates, and fixed rational-curve companions ALL stall at Liouville exponent $d$ ($= 3$ for $\sqrt[3]{2}$). Breaking it requires a **genuinely transverse** arithmetic row $J$ with $\operatorname{rank}(M \oplus J) = \operatorname{rank}(M) + 1$ over $\mathbb{Q}$, controlled denominator & Minkowski norm, AND failure on Mahler's char-$p$ algebraic power series (`T03`)!

## Your 4-Part Mission
1. **Explicit Construction on the Integral Four-Ghost Lattice for $\theta^3 = 2$:**
   - Construct explicit fixed primitive maps $P, Q$ of rank $\le 4$ on the integral four-ghost lattice for $\theta^3 = 2$ (and test maps *between different lattices* — NOT just endomorphisms of one fixed lattice, per Astra's Campaign 01 recommendation!).
   - Compute exact **Smith Normal Forms** at the primes $p = 2, 3, 109$ AND the **complete Minkowski norms** at BOTH the baseline point $(2, 1)$ ($2^3 - 2\cdot 1^3 = 6 = 2\cdot 3$) AND the close approximation $(92, 73)$ ($92^3 - 2\cdot 73^3 = 2\cdot 3\cdot 109$), plus a third convergent $(58, 46)$ or $(635, 504)$ ($635^3 - 2\cdot 504^3 = 256047875 - 256047872 = 3$!!).
2. **Transversality, Saturation & Payback Audit (NO Locally Chosen Minors!):**
   - Test rigorously whether the candidate evaluation row is **linearly independent of the interpolation row space over $\mathbb{Q}$** (recording the exact rank increment *after saturation*!), preserves the claimed horizontal order (`U1`–`U2`), and satisfies a genuine cost bound on an explicit infinite family (remember: a locally chosen minor does NOT supply a global row, and the payback ratio for a nonzero global scalar against its complete product-formula cost cannot exceed $1$ unless the bad point forces vanishing or an exceptional relation!).
3. **Equal-Characteristic Mahler Control (`T03`):**
   - Repeat the EXACT SAME map and rank calculation on Mahler's characteristic-$p$ control ($\alpha = \sum_{k\ge 0} t^{-p^k} \in \mathbb{F}_p((t^{-1}))$, $\alpha^p - \alpha = t^{-1}$, approximation exponent $p > 2$)!
   - Verify explicitly whether your candidate mechanism genuinely distinguishes char $0$ from char $p$ (failing on Mahler's series!) OR whether it survives in char $p$ (which immediately disqualifies it as a Roth engine!).
4. **Sharp Dichotomy Theorem & Verification Script:**
   - Either exhibit an explicit nonzero common determinant with a proved gain beyond iterating `Theorem W` (failing on Mahler), **OR** prove a clean **Bounded-Class Obstruction Theorem** covering all primitive maps $P, Q$ of rank $\le 4$ (and general rank $r$) between integral ghost lattices for $\theta^3 = 2$!
   - Deliver a standalone runnable SymPy script (`verify_w2b_07_cubic_transverse_row.py`) checking every Smith normal form, Minkowski norm, rank increment, and Mahler control.
