# Wave 16 · P0 Top-Priority Probe (`W16-6P2` · GPT-6 Pro · Strand A [43%]: Cross-Prime Coupling & `Dedekind` Join–Meet Under the Hardened 5-Point Gate)

## Objective & Pure-Mathematical Filter Rule

You are given the unmodified 41-file Lean 4 statement archive `statements_only.tar` (`346,624` bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). Follow the **Pure-Mathematical Filter Rule** strictly: **ONLY mathematical contradictions, explicit counterexamples, and proved obstructions count.** Never assume any conjectural archive statement (`ExtendedRiemannHypothesis.lean:8-12`, `ArtinHolomorphy.lean:42-51`, `DedekindConjecture.lean:10-22`, `SharpMordellConjecture.lean`, etc.) or any `.statement` placeholder. Label every major claim explicitly as `PROVED`, `REFUTED`, `COMPUTED`, or `OPEN`.

### Exact Verified Ground Truth (Pinned Starting Point)

1. **Archive Targets:**
   - `statements_only/ExtendedRiemannHypothesis.lean` (lines `8–12`): analytic continuation of $(s-1)\zeta_F(s)$ and all zeros in $\Re s > 0$ on $\Re s = 1/2$.
   - `statements_only/ArtinHolomorphy.lean` (lines `27–51`): `inertiaInvariants`, `IsFrobeniusAt`, `IsEulerFactor`, and entireness of nontrivial irreducible Artin $L$-functions.
   - `statements_only/DedekindConjecture.lean` (lines `10–22`): `Quotient` ($\zeta_K / \zeta_k$ entire) and **`Compositum`** (join–meet holomorphy: $g(s)\,\zeta_K(s)\zeta_M(s) = \zeta_{K\sqcup M}(s)\zeta_{K\sqcap M}(s)$ for intermediate number fields $K, M$).
   - `statements_only/SharpMordellConjecture.lean` (lines `88–105`): base-field valuation-ring-wise `dlog`-cone integrality (`IsIntegralForm`), which by the Unit-Witness Lemma (`da = (1+a)d\log(1+a)` over any valuation subring $O\subseteq K$) unifies the four local Diophantine integrality predicates across Items 1–5.
2. **Pinned Analytic & Orientation Fixture (`A_5` Quintic, `SI-05`):**
   - $h(T) = T^5 - T^4 - 18T^3 - 15T^2 + 13T + 3$, discriminant $\Delta = 41959^2$, Galois group $A_5$ over $\mathbb{Q}$.
   - The two conjugate 3-dimensional irreps $\chi_3, \chi_{3'}$ take values $\frac{1 \pm \sqrt{5}}{2}$ on the two 5-cycle classes $5A, 5B$. With oriented 5-cycle sign $\varepsilon_p \in \{+1, -1\}$ (`0` off 5-cycles), the primes $5, 7, 11$ carry oriented labels `-, +, -` (and the $k$-th power carries the Legendre symbol $(k/5)$).
   - At $p=11$, the local Euler factors $1 \pm \sqrt{5}\,T + 11T^2$ share the $F^2$ polynomial $X^2 + 17X + 121$ (quadratic constant-field blindness, `SI-07(d)`), and eigenvalue `11` separates genuine tensor multiplicities `(2, 0)` from every counterfeit `(2+8m, -8m)`.
   - Proper-subgroup positivity fails to exclude the virtual character $-\chi_3 + \chi_{3'} + \chi_4$ (passes all `43` induced monomial tests from all `156` subgroups of $S_5$, yet has multiplicity `-1`).
3. **Pinned Obstructions & Anti-Tautology Controls (`SI-06`, `SI-07`, `SI-09`, Metric Sign):**
   - **Labelled-jet colength barrier (`SI-06`):** $d$ residue centres force colength $d\binom{m+1}{2}$ (`d=3, m=4 \implies 30`), Hermite determinant $\prod (b_k - b_i)^{m^2} = 2^{16}$ for $b = (-1,0,1)$, and signed $m$-jet cost $\binom{m+1}{2}$ per prime.
   - **Conservation barrier (`SI-09`):** Linear index accounting (`Test C` $1225 = 35 \cdot 35$, product formula $\sum_v v(x)\log N_v = 0$, and Deligne norm $\widehat{\deg} D = -\frac{1}{2}\log(1+n^2) \to -\infty$ on $\mathbb{Z}^3$) nets to $\le 0$.
   - **Metric-only sign nonidentifiability:** On $V = L \oplus L$ with trivial Hermitian line $L$ and $A=I$, $J_+ = \begin{pmatrix}2&1\\1&0\end{pmatrix}$ and $J_- = -J_+$ have identical Hermitian norm, $\det = -1$, signature $(1,1)$, and $J^* J$, yet $\operatorname{tr}(J_\pm A^f) = \pm 2$ for every $f \ge 1$.
   - **Quadratic off-diagonal identity:** For $S_X(f) = \sum_{p\le X} \log p\, f(g_p)$ ($f \in \mathscr{C}_0(A_5)$, $\sum_g f(g) = 0$),
     $$|S_X(f)|^2 = \sum_{p\le X}(\log p)^2 |f(g_p)|^2 + B_X(f), \qquad B_X(f) := \sum_{\substack{p,q\le X\\p\ne q}} \log p \log q\, f(g_p)\overline{f(g_q)}.$$
     Controlling $B_X(f) = O(X^{2-2\delta}(\log X)^{2A})$ is a quadratic reformulation of $|S_X(f)| = O(X^{1-\delta}(\log X)^A)$, **not** yet a mechanism. Meanwhile, ordinary scheme fibres satisfy $\mathrm{Spec}\,\mathbb{Z} \times_{\mathrm{Spec}\,\mathbb{Z}} \mathrm{Spec}\,\mathbb{Z} = \mathrm{Spec}\,\mathbb{Z}$ and $\mathbb{F}_p \otimes_{\mathbb{Z}}^L \mathbb{F}_q = 0$ ($p \ne q$), so nontrivial $p \ne q$ coupling must arise EITHER via **shared global archimedean/rational/automorphic/Habiro bulk over ordinary $\mathrm{Spec}\,\mathbb{Z}$** OR via an enriched non-scheme base geometry.

---

## The Hardened Five-Point Acceptance Gate (All 5 Must Be Audited Explicitly!)

Any proposed global cross-prime or unified mechanism counts as genuine foundational progress **only if it satisfies ALL FIVE gates** (any failure must be explicitly logged as `REFUTED` within its stated hypotheses or `OPEN` at the exact first missing theorem):

1. **Gate 1 — Non-Factorizable Global Coupling ($p \ne q$):** Constructs a genuine global constraint coupling distinct primes $p \ne q$ that does NOT decompose additively as $\sum_v \phi_v$ (`B_{p,q} \ne 0` or coupled global/bulk obstruction). Explicitly welcome **both** ordinary-$\mathrm{Spec}\,\mathbb{Z}$ global bulk mechanisms (Weil explicit formula, Arakelov Green's currents / Hodge index, automorphic Hecke commutativity $[T_p, T_q] = 0$, Habiro cyclotomic completion $\widehat{\mathbb{Z}[q]}$) **and** enriched non-scheme base proposals.
2. **Gate 2 — Intrinsic Oriented Data Preservation:** Retains the signed/oriented $A_5$ 5-cycle invariant (`-, +, -` at `5, 7, 11`, surviving the $J_\pm$ metric-only obstruction) *intrinsically* — NOT by bolting on an uncoupled auxiliary orientation character.
3. **Gate 3 — Non-Tautological Consequence & Sub-Conservation Scaling:** Derives a checkable mathematical consequence NOT smuggled into the axioms. Any positivity claim must beat `SI-06`'s $d\binom{m+1}{2}$ labelled-jet colength barrier and avoid nonlinear repackagings (squaring, exponentiating, Cauchy–Schwarz, Gram determinants) of zero-net product-formula conservation without assuming an unproved height or zero-free lower bound.
4. **Gate 4 — Disjunctive Char-0 / Finite-Field Account:** *Either* specify the exact transfer (and obstruction) between Frobenius-free finite-field off-diagonal bounds ($\mathbb{F}_{q^r}$) and $\mathbb{Z}$ *OR* prove cleanly why the $\mathbb{Z}$ coupling depends on archimedean / characteristic-zero structure absent in $\mathbb{F}_q[t]$.
5. **Gate 5 — Global Positivity Link OR Formal Class-Impossibility Theorem:** *Either* construct an explicit mathematical link connecting the cross-prime coupling to adelic `Disc` / `dlog`-cone positivity (Items 1–5) *OR* prove a **formal impossibility theorem** against a precisely defined broad class of couplings (not merely exhibiting two different formulas!).

---

## Mandatory Tasks

### Task 1 — Exact `DedekindConjecture.Compositum` Join–Meet Cokernel Analysis on $A_5$ (`h(T)`, $\Delta = 41959^2$)
1. Using the exact subgroup lattice of $A_5$ (`59` subgroups in `9` conjugacy classes: $1, C_2, C_3, V_4, C_5, S_3, D_{10}, A_4, A_5$), explicitly analyze the **join–meet morphism**
   $$\Phi_{H, H'}:\ \mathbb{Q}[A_5/H] \oplus \mathbb{Q}[A_5/H'] \longrightarrow \mathbb{Q}[A_5/(H \cap H')]$$
   corresponding to `DedekindConjecture.lean:15-20` ($\zeta_{K\sqcup M}\zeta_{K\sqcap M} / (\zeta_K\zeta_M)$ where $K = L^H, M = L^{H'}, K\sqcup M = L^{H\cap H'}, K\sqcap M = L^{\langle H, H'\rangle}$).
2. Compute the **exact character decomposition** of $\ker \Phi_{H, H'}$, $\operatorname{im} \Phi_{H, H'}$, and $\operatorname{coker} \Phi_{H, H'}$ (and of the virtual quotient $\operatorname{Ind}_{H\cap H'}^{A_5} 1 + \operatorname{Ind}_{\langle H, H'\rangle}^{A_5} 1 - \operatorname{Ind}_H^{A_5} 1 - \operatorname{Ind}_{H'}^{A_5} 1$) across all representative pairs $(H, H')$!
3. **Sharp discrimination test:**
   - Which exact subgroup pairs $(H, H')$ have $\chi_3$ or $\chi_{3'}$ appearing in $\operatorname{coker} \Phi_{H,H'}$ (or in the `Compositum` quotient)?
   - Can $\Phi_{H, H'}$ (or ANY rational/integral join–meet map built from permutation representations $\mathbb{Q}[A_5/H]$) EVER produce different multiplicities for $\chi_3$ and $\chi_{3'}$ — i.e., **separate $5A$ from $5B$** (`5, 7, 11` $\mapsto -, +, -$)? Prove the exact theorem (`PROVED` / `REFUTED`) explaining what Galois/outer-automorphism symmetry forces $\operatorname{mult}(\chi_3) = \operatorname{mult}(\chi_{3'})$ on every rational permutation cokernel, and what minimal extra oriented datum (e.g., $\mathbb{Q}(\sqrt{5})$-linear or twisted join–meet, or $C_5$-character orientation) breaks that symmetry!
   - Compute exact local Euler-factor ratios at primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59\}$ for the sharpest `Compositum` pair on $h(T) = T^5 - T^4 - 18T^3 - 15T^2 + 13T + 3$.

### Task 2 — Head-to-Head 5-Point Gate Audit of Cross-Prime ($p \ne q$) Coupling Mechanisms Over $\mathbb{Z}$
Evaluate rigorously the four strongest candidate architectures for coupling distinct primes $p \ne q$ in $B_X(f)$:
1. **Archimedean / Explicit-Formula Bulk over $\mathrm{Spec}\,\mathbb{Z}$** (Weil explicit formula / Mellin–Fourier duality linking prime sums to spectral zeros at $\infty$);
2. **Automorphic / Hecke Commutativity Bulk over $\mathrm{Spec}\,\mathbb{Z}$** ($[T_p, T_q] = 0$, Rankin–Selberg / icosahedral modularity of $A_5$);
3. **Habiro Cyclotomic Completion / Adelic `dlog`-Cone Bulk over $\mathrm{Spec}\,\mathbb{Z}$** ($\widehat{\mathbb{Z}[q]}$ gluing roots of unity across primes, or global valuation-cone witnesses);
4. **Enriched Base / Two-Leg Shtuka Geometry** (non-scheme self-product overcoming $\mathbb{F}_p \otimes_{\mathbb{Z}}^L \mathbb{F}_q = 0$).

For EACH of (1)–(4), fill out an exact **Gate 1–5 matrix** (`PASS` / `FAIL` / `OPEN`), proving every `FAIL` by explicit counterexample/obstruction and naming the **exact first unproved theorem** at every `OPEN` wall (never smuggling `ERH`, `ArtinHolomorphy`, or `abc`!).

### Task 3 — Rival 1 vs. Rival 2 Showdown: Construct a 5-Gate Survivor OR Prove a Formal Class-Impossibility Theorem (Gate 5)
1. **If a genuine 5-Gate survivor exists** linking the oriented $A_5$ cross-prime carrier to the valuation-ring-wise `dlog`-cone / adelic `Disc` engine, construct it explicitly with a non-tautological checkable computation on $h(T)$ (`41959^2`) AND `11a1`.
2. **Otherwise (Gate 5 Formal Impossibility Branch):** Do NOT stop at "two different formulas." Define a **precise mathematical class $\mathcal{C}$ of coupling constructions** (explicitly encompassing: (a) valuation-ring-wise local `dlog`-cone / graded filtrations, (b) unoriented Hermitian metric readouts generalizing $J_\pm$, (c) rational join–meet permutation functors over $\mathbb{Q}$, and (d) nonlinear scalar repackagings of zero-net prime-additive conservation laws), and **PROVE a formal theorem** showing that NO construction in $\mathcal{C}$ can both (i) distinguish the oriented $5A$ vs $5B$ classes of $h(T)$ and (ii) produce a sub-conservation bound beating `SI-06` / exponent `1` on $B_X(\varepsilon)$ without an external cross-prime / spectral positivity input. State the **exact boundaries of $\mathcal{C}$** (what mechanisms sit OUTSIDE $\mathcal{C}$ and therefore remain mathematically open!).

---

## Verified Offline Python/SymPy Starter (Check & Extend in Your Verification)

```python
import sympy as sp

T = sp.Symbol('T')
h = T**5 - T**4 - 18*T**3 - 15*T**2 + 13*T + 3
disc_h = sp.discriminant(h, T)
assert disc_h == 41959**2 and sp.isprime(41959)

# Check irreducible mod 5, 7, 11 (5-cycle primes in A_5)
for p in [5, 7, 11]:
    f_mod = sp.Poly(h, T, modulus=p)
    assert f_mod.is_irreducible, f"Expected irreducible mod {p}"

# Verify J_pm metric-only sign obstruction
J_plus = sp.Matrix([[2, 1], [1, 0]])
J_minus = -J_plus
assert J_plus.det() == -1 and J_minus.det() == -1
assert J_plus.H * J_plus == J_minus.H * J_minus
assert J_plus.trace() == 2 and J_minus.trace() == -2

# Verify SI-06 labelled-jet colength and Hermite determinant controls
d, m = 3, 4
colength = d * sp.binomial(m + 1, 2)
assert colength == 30
b = [-1, 0, 1]
herm_det = 1
for i in range(len(b)):
    for k in range(i + 1, len(b)):
        herm_det *= (b[k] - b[i]) ** (m**2)
assert herm_det == 2**16

# Verify A_5 character degrees sum of squares: 1^2 + 3^2 + 3^2 + 4^2 + 5^2 = 60
assert 1**2 + 3**2 + 3**2 + 4**2 + 5**2 == 60
print("Starter PASS: disc(h)=41959^2, h irreducible mod 5/7/11, J_pm & SI-06 & A_5 controls verified.")
```

## Deliverable Requirements
1. Self-contained Markdown report with complete proofs, exact $A_5$ join–meet character/cokernel tables, exact Gate 1–5 audit matrix across all 4 coupling architectures, formal class-impossibility theorem (or 5-gate construction) with exact scope limits, and exact prime evaluations on $h(T)$ and `11a1`.
2. Offline Python/SymPy verification of all group-theoretic character decompositions, cokernel dimensions, matrix identities, and Frobenius factorizations, including mutation controls that fail when corrupted.
3. Explicitly verify the attached `statements_only.tar` SHA-256 (`fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`) and cite exact archive line ranges.
