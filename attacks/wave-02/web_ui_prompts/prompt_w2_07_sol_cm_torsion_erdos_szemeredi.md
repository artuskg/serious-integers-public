# Stage-B Wave 2 — Sol `xhigh` Campaign 07: The CM-Relative Torsion-Degree Lemma (`TorsionConjecture.lean`) & `ErdosSzemeredi.lean` (`tower 9`)

**Premise (fixed):** Assume Levent Alpöge & colleague's attached 41 Lean 4 statement files (`statements_only.tar`) are mathematically sound. Pure-Mathematical Filter Rule applies.

---

## 1. Wave 1 Proven Launchpad (Already Verified — Start Here!)

1. **`TorsionConjecture.lean` (`ack 6 (g+9)` over maximal CM compositum $\mathbb{Q}^{\mathrm{cm}}$):**
   - **No multiplicative Bogomolov gap on $\mathbb{Q}^{\mathrm{cm}}$ (Astra + Campaign 08):** Taking $u = (3+4i)/5$ and $x_m^m = u$ gives $x_m \in \mathbb{Q}^{\mathrm{cm}} \setminus \mu_\infty$ with $h(x_m) = h(u)/m \to 0$. Any proof architecture relying on a uniform multiplicative height lower bound on $\mathbb{Q}^{\mathrm{cm}}$ is **mathematically impossible**.
   - **Exact group-theoretic formulation (Campaign 08):** Let $c \in G_{\mathbb{Q}}$ be complex conjugation and
     $$N_{\mathrm{cm}} := \overline{\langle [c, \sigma] : \sigma \in G_{\mathbb{Q}} \rangle^{\mathrm{normal}}} \trianglelefteq G_{\mathbb{Q}}.$$
     Then $\mathbb{Q}^{\mathrm{cm}} = \overline{\mathbb{Q}}^{N_{\mathrm{cm}}}$, and for an abelian variety $A/K$, the subgroup fixing $K\mathbb{Q}^{\mathrm{cm}}$ is $G_K \cap N_{\mathrm{cm}}$. Thus `TorsionConjecture.lean` is equivalent to an effective **CM-relative torsion-degree lemma**: bounding $|A(K\mathbb{Q}^{\mathrm{cm}})_{\mathrm{tors}}| = |A_{\mathrm{tors}}^{G_K \cap N_{\mathrm{cm}}}| \le (d\,\mathrm{ack}(6, g+9))^{\mathrm{ack}(6, g+9)}$.
   - **Class-number / ERH-strength lower bound (Fable R2):** For primes $p \equiv 3 \pmod 4$, applying `TorsionConjecture.lean` ($g=1$, CM elliptic curves with endomorphism ring $\mathcal{O}_{\mathbb{Q}(\sqrt{-p})}$) implies
     $$h(-p) \ge \frac{p^{1/C}}{2C}, \qquad C = \mathrm{ack}(6, 10)!!$$
     Wait: **verify this deduction carefully** — because `ack 6 10` is only ONE jump above tower level (and compare it against Siegel's ineffective $h(-p) \gg_\varepsilon p^{1/2-\varepsilon}$ and Tatuzawa / Goldfeld–Gross–Zagier / ERH / sharp-abc!).
2. **`ErdosSzemeredi.lean` (`tower 9`, bounded degree):**
   - Full Erdős–Szemerédi sum-product conjecture in bounded degree $d$ (near-quadratic 3-set and near-optimal many-fold growth) with `tower 9`, threshold necessarily depending on $d$ (proving the engine is height/Subspace-based, NOT pure incidence geometry).

---

## 2. Your 4-Part Deep Research Mission

### Part A — Exact Verification & Sharpening of the Class-Number Implication (`h(-p) >= p^(1/C)/(2C)`) and CM Abelian Varieties
1. Inspect `TorsionConjecture.lean` line-by-line in `statements_only.tar` (`L43`, `L68–86`).
2. **Verify Fable's $h(-p)$ deduction with 100% rigor:**
   - For a CM elliptic curve $E/\mathbb{Q}(j(E))$ with $\mathrm{End}(E) = \mathcal{O}_F$ ($F = \mathbb{Q}(\sqrt{-p})$, $p \equiv 3 \pmod 4$), the Hilbert class field $H = F(j(E))$ has degree $[H : \mathbb{Q}] = 2 h(-p)$, and by Main Theorem of Complex Multiplication, $H(E_{\mathrm{tors}})$ is an **abelian** extension of $F$ — wait: is $H(E_{\mathrm{tors}}) \subset \mathbb{Q}^{\mathrm{cm}}$?!
   - **CHECK THIS SUBTLETY RIGOROUSLY!!** For $E$ with CM by $F = \mathbb{Q}(\sqrt{-p})$, complex conjugation $c$ acts on $\mathrm{Gal}(F^{\mathrm{ab}}/F)$ by INVERSION (actually $c \sigma c^{-1} = \bar\sigma$, NOT central unless $\sigma$ is fixed by complex conjugation!). So which exact torsion subgroup $E[m]$ actually lies inside $H \cdot \mathbb{Q}^{\mathrm{cm}}$ (i.e. is fixed by $G_H \cap N_{\mathrm{cm}}$)?!
   - Compute the **EXACT subgroup** $E(H \cdot \mathbb{Q}^{\mathrm{cm}})_{\mathrm{tors}}$ for CM elliptic curves (using Shimura reciprocity / Galois action of $[c, \sigma]$ on $\mathbb{A}_F^\times / F^\times$!) and determine whether $E[\mathfrak{p}] \subset E(H\mathbb{Q}^{\mathrm{cm}})$ (where $\mathfrak{p} = (\sqrt{-p})$ has norm $p$!) holds unconditionally — thereby rigorously verifying (or correcting!) the exponent in $h(-p) \ge p^{1/C}/(2C)$!
3. **Also test NON-CM elliptic curves $E/K$:** Over $\mathbb{Q}^{\mathrm{cm}}$, by Serre's Open Image Theorem, $\rho_{E,\ell}(G_K) \subset \mathrm{GL}_2(\mathbb{F}_\ell)$ is large; compute $\rho_{E,\ell}(G_K \cap N_{\mathrm{cm}})$! Since $N_{\mathrm{cm}}$ contains the derived subgroup $[G_{\mathbb{Q}}, G_{\mathbb{Q}}]$? Wait: $N_{\mathrm{cm}}$ is the normal closure of $[c, \sigma]$, which is strictly smaller than $[G_\mathbb{Q}, G_\mathbb{Q}]$ (every totally real abelian-over-totally-real... wait: $\mathrm{Gal}(\mathbb{Q}^{\mathrm{cm}}/\mathbb{Q})$ is the maximal quotient where $c$ is central!). Compute explicitly what $\rho_{E,\ell}(G_K \cap N_{\mathrm{cm}})$ equals inside $\mathrm{GL}_2(\mathbb{F}_\ell)$ when $\rho_{E,\ell}(G_K) = \mathrm{GL}_2(\mathbb{F}_\ell)$ (since $c$ has eigenvalues $+1, -1$, its conjugates generate ALL of $\mathrm{SL}_2(\mathbb{F}_\ell)$ for $\ell \ge 5$!!).
   - **WAIT A SECOND — PROVE THAT!!** In $\mathrm{GL}_2(\mathbb{F}_\ell)$ ($\ell \ge 5$), $\det(c) = -1$ and $c \notin Z(\mathrm{GL}_2)$, so the normal closure of $\{[c, g] : g \in \mathrm{GL}_2(\mathbb{F}_\ell)\}$ is **ALL OF $\mathrm{SL}_2(\mathbb{F}_\ell)$**! Does that mean for ANY non-CM elliptic curve with surjective mod-$\ell$ image, $E[\ell]^{G_K \cap N_{\mathrm{cm}}} = 0$ AUTOMATICALLY, reducing `TorsionConjecture` for $g=1$ to **effective Serre open image / effective non-surjective modular curves $X_0(\ell), X_{\mathrm{ns}}^+(\ell), X_{\mathrm{s}}^+(\ell)$** + **CM class-number lower bounds**?!
   - Generalize this exact group-theoretic calculation to $\mathrm{GSp}_{2g}(\mathbb{F}_\ell)$ for arbitrary dimension $g$!

### Part B — How `TorsionConjecture.lean` (`ack 6 (g+9)`) Connects to `EffectiveFaltings` / `Vojta` / `ModularCurves` / `SiegelZero`
1. Using your exact $\mathrm{GSp}_{2g}(\mathbb{F}_\ell)$ commutator theorem from Part A, trace the **complete proof blueprint** of `TorsionConjecture.lean` from the earlier files in `statements_only.tar` (`EffectiveFaltings`, `AbcInequality`, `BombieriLangHeights`, `EffectiveSubspace`, `ERH` / `SiegelZero` / `Goldfeld`!).
2. Specifically check the exact Ackermann index **`ack 6 (g+9)`**! Remember `ack 6` is **one Ackermann row above tower level** (`tower` = `ack 5`!). Which earlier theorem in `statements_only.tar` has `ack 6` or `tower` — and why does `TorsionConjecture.lean` land at `ack 6 (g+9)` (NOT `ack 13` or `ack 21`)?!

### Part C — Dissecting `ErdosSzemeredi.lean` (`tower 9`) from `EffectiveSubspace.lean` / `ConstantZero.lean`
1. Inspect `ErdosSzemeredi.lean` (`L43–54`) in `statements_only.tar` (both the 3-set sum-product bound and the many-fold growth bound).
2. **Reconstruct the exact proof reduction** from `EffectiveSubspace.lean` / `Vojta` / `Abc` / `ConstantZero.lean` to `ErdosSzemeredi.lean`!
   - Recall how Chang / Solymosi / Bourgain–Chang / Corvaja–Zannier / Amoroso–Viada / Bombieri–Zannier use the **Subspace Theorem** (or unit-equation bounds in bounded degree, e.g. $x + y = z$ with $x, y, z$ in a finitely generated multiplicative subgroup of rank $r$!) to prove sum-product bounds — wait: classical Subspace Theorem bounds $|A \cdot A|$ when $|A + A|$ is small (or $|A + A|$ when $|A \cdot A|$ is small) ONLY for **bounded rank**, whereas `ErdosSzemeredi.lean` holds for **ARBITRARY finite subsets $A \subset \overline{\mathbb{Q}}$ of bounded degree $d$**!
   - **HOW does effective `Abc` / `Vojta` / `EffectiveSubspace` imply full Erdős–Szemerédi in bounded degree $d$?!** (Hint: check the exact relation between $|A+A| \le K |A|$ and $|A\cdot A| \le K |A|$ via Freiman's theorem + Bogomolov/height bounds + $S$-unit / Subspace / Vojta / projective-point height inequalities on $(a+b)(c+d)$ or $a_1 b_1 + a_2 b_2 = a_3 b_3$!)
   - Check why the constant is specifically **`tower 9`** (and NOT `ack 6` or `ack 13`)!

### Part D — Exact Verification Script
Deliver `verify_w2_07_cm_torsion_sumproduct.py` verifying:
1. Exact normal closure of $[c, g]$ in $\mathrm{GL}_2(\mathbb{F}_\ell)$ and $\mathrm{GSp}_{2g}(\mathbb{F}_\ell)$ for small primes $\ell$ and $g = 1, 2$;
2. Exact Shimura reciprocity calculation of $E(H\mathbb{Q}^{\mathrm{cm}})_{\mathrm{tors}}$ for CM elliptic curves $E$ of discriminant $-p$ ($p = 7, 11, 19, 23, 31, 43, 67, 163$);
3. Quantitative sanity check of your `ErdosSzemeredi` reduction chain and `tower 9` / `ack 6 (g+9)` constant budget.
