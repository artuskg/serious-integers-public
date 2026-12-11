# Carbon Contrarian Mathematical Review — Wave 16 Foundational Attack Plan (v2)

**Scope:** Strict 3-file audit (`attacks/wave-16/w16_foundational_attack_plan.md`, `PLAN.md`, `calibration/ATLAS.md`).
**Verdict:** v2 properly sidelines conservation tautologies and P3 drift, but contains **two over-exclusions and one fatal loophole** in the 5-Point Gate, **over-allocates Lean formalization inside Strand B** at the expense of the actual local-to-global bottleneck, and risks a **2-adic formal-group mirage in Strand C**.

---

## 1. Critique of the 5-Point Acceptance Gate & $\mathbb{F}_p \otimes_{\mathbb{Z}} \mathbb{F}_q = 0$ Framing

The $\mathbb{F}_p \otimes_{\mathbb{Z}}^L \mathbb{F}_q = 0$ framing mistakes *local fibre intersection* for *global coupling*. In arithmetic geometry, distinct primes almost never interact via a non-scheme base product $\mathrm{Spec}\,\mathbb{Z} \times_{\mathcal{B}} \mathrm{Spec}\,\mathbb{Z}$; they couple through **shared global rational or archimedean bulk**.

### A. Accidental Exclusions (False Negatives Against Genuine Mechanisms)
1. **Gate 1 excludes Archimedean / Adelic / Automorphic Bulk Coupling:** Weil's explicit formula, Arakelov Green's currents, automorphic spectral trace formulas, and Berkovich/adelic potential theory all live over *ordinary* $\mathrm{Spec}\,\mathbb{Z}$ (where $\mathbb{F}_p \otimes_{\mathbb{Z}}^L \mathbb{F}_q = 0$ holds verbatim). They couple $p \ne q$ indirectly: both primes constrain a single global object in $K^\times$, $\mathbb{A}_{\mathbb{Q}}^\times / \mathbb{Q}^\times$, or $L^2(G(\mathbb{Q})\backslash G(\mathbb{A}))$, mediated by the archimedean place $\infty$ or Hecke commutativity $[T_p, T_q] = 0$. Demanding a non-scheme-theoretic direct $p \ne q$ fibre product risks throwing out genuine analytic, Arakelov-positivity (Hodge index / Zhang–Ullmo), or Habiro-ring ($\widehat{\mathbb{Z}[q]}$ cyclotomic completion) mechanisms that operate over standard $\mathbb{Z}$.
2. **Gate 4 over-constrains Characteristic-Zero Mechanisms:** Under **Rival 2** (which v2 adopts operationally after Lane E's `0/31` mergers), the $\mathbb{F}_{7^r}$ Frobenius-free polynomial/Stepanov engine (Item 7) and the $\mathbb{Z}$ mechanism can be *genuinely distinct cousin engines*. Requiring *every* global $\mathbb{Z}$ cross-prime candidate to explain $\mathbb{F}_{7^r}$ transfer elevates **Rival 1** into a mandatory filter.
   - *Fix for Gates 1 & 4:* Redefine Gate 1 as **"Non-Factorizable Global Coupling ($B_{p,q} \ne 0$ or joint global constraint not decomposing as $\sum_v \phi_v$)"** regardless of whether the base is $\mathrm{Spec}\,\mathbb{Z}$ or exotic. Make Gate 4 disjunctive: *either* specify the $\mathbb{F}_{q^r} \to \mathbb{Z}$ transfer *or* prove why the $\mathbb{Z}$ coupling relies on archimedean/characteristic-zero structure absent in $\mathbb{F}_q[t]$.

### B. Remaining Vulnerability (Disguised Tautologies Still Slip Through)
1. **Nonlinear Re-packaging & Escape-Clause Exploitation (Gates 3 & 5):** `ATLAS.md` notes that `prime_additive = nonlinear` triggers *"a note, never a kill"*. A candidate can take a zero-net product-formula identity ($\sum_v v(x)\log N_v = 0$), exponentiate or square two shifted global rational functions ($|\sum_p \dots|^2$ or Cauchy–Schwarz / Gram determinants of local `dlog` witnesses), preserve a trivial skew-Hermitian $J_\pm$ sign via an auxiliary orientation character (passing Gate 2), output a true but classical resultant/discriminant identity (passing Gate 3), and claim the **"Sharp Separation"** branch of Gate 5 without advancing positivity by an inch.
   - *Fix for Gate 3 & 5:* Require **Super-Quadratic / Sub-Conservation Scaling** on `SI-06`/`SI-10`: any candidate taking the "positivity" branch must beat the $d\binom{m+1}{2}$ labelled-jet colength barrier (`SI-06`) *without* an unproved height lower bound, OR if taking Gate 5's "separation" branch, must prove an **impossibility theorem** against a named class of couplings (not merely exhibit two different formulas).

---

## 2. Strand B (`dlog`-Cone & $I_1^{\otimes 8} \subsetneq I_8$ → Global `Disc` / $\psi$ Positivity)

### A. Sharpest Mathematical Obstruction
Local valuation-ring `dlog`-cone integrality (`RegularOn ↔ c · dlog u_1 ∧ … ∧ dlog u_g`, $u_i \in O_v^\times$) is **purely $v$-adic and profinitely flexible**: by weak approximation, one can choose utterly unrelated local units $u_i^{(v)} \in O_v^\times$ at each place $v$, and total ordering of each value group collapses sums locally onto 1D determinant lines.

Global positivity (`(1+\varepsilon)c(P) - \widehat{\deg}(\overline{\psi}_P)` / `DiscLe` / `WeilOfDiscs`) fails locally-to-globally at **three coupled walls**:
1. **Global Unit Rigidity vs. Adelic Witness Coherence:** Replacing local $u_i^{(v)} \in O_v^\times$ by *simultaneous global/adelic witnesses* in a fixed finite extension $E/F$ (orders $2g..4g$) collapses local flexibility into Dirichlet's unit theorem ($\mathrm{rk}\,\mathcal{O}_{E,S}^\times = |S|-1$) plus $S$-class group obstructions. You cannot align optimal ceiling-rounded fractional generators ($I_8$ vs $I_1^{\otimes 8}$) simultaneously across all ramified primes and $\infty$ using one global rational presentation without paying a degree/discriminant penalty $[E:F]$.
2. **Archimedean Triangle Inequality Breaks Ultrametric Collapse:** Opus 5.5's Unit-Witness collapse relies on the *ultrametric* value group ordering. At $v \mid \infty$, `dlog u` norms suffer destructive/constructive interference (`SI-02` complex disc suprema $M_2 \ge 2.70955$, `SI-10` $(1, N-1, N)$ cusp gap $\to \infty$). No local non-archimedean filtration ($7/8, 5/4$) controls the archimedean Green's function blow-up near boundary cusps.
3. **Conservation Barrier on Global `dlog` Pullbacks:** For any global $u \in E^\times$, the product formula forces $\sum_v \log |u|_v = 0$. Any linear or determinant-line combination of global `dlog` witnesses nets to $\le 0$ (`SI-09`) unless coupled to an **archimedean curvature / Milnor–Wood / Hodge-index inequality** where second-variation positivity overrides first-order conservation.

### B. Decisive Experiment & 30% Allocation Critique
- **Misallocation Warning:** Spending immediate `Astra 6.2 max` + `Opus 5.5` Gate-B bandwidth formalizing the *already-understood* local Unit-Witness equivalence in Lean `4.34.1` is **P1 consolidation disguised as P0 discovery**. As v2 itself admits (§1.B.1), unifying the 4 local predicates does *not* advance the global principle.
- **Decisive Cheap Experiment (Python/SymPy before Lean):** On `SI-02` ($E_0: y^2 = x^3 - 2x$, $P=(-1,1)$, $f=x^2/2$) and `SI-10` ($\mathbb{P}^1$ cusp $(1, N-1, N)$), compute the **Adelic Witness Defect** $\Delta_{\mathrm{glob}}(m, E/F)$: compare $\sum_v \text{local optimal } I_m(O_v)$ against the infimum over *single-field global `dlog` witnesses* in $E/F$ of bounded degree ($[E:F] \le 8$, $m \in \{1, 4, 8\}$). Test whether the $I_1^{\otimes 8} \subsetneq I_8$ local gain (`1` bit at $p=2$) is strictly swallowed by $\frac{1}{[E:\mathbb{Q}]}\log |D_{E/\mathbb{Q}}|$ + archimedean suprema whenever one enforces a *single* global witness tuple across $\{2, \infty, \text{poles}(P)\}$.

---

## 3. Strand C ($E_4: y^2 = x^3 - x + 4$, $E_{2^k}$ Family & Graded Filtration)

### A. The Hidden Trap making $E_{2^k}$ Inconclusive
All curves in $E_{2^k}: y^2 = x^3 - x + 2^k$ ($k \ge 2$) share the **exact same cubic/linear terms $x^3 - x$** and perturb only the constant term by $2^k \equiv 0 \pmod 4$. In 2-adic valuation geometry:
- Wild ramification of 2-torsion / 4-torsion and the leading Artin–Schreier / Hasse–Witt splitting of the formal group at $p=2$ are governed by the lower Newton-polygon faces of $x^3 - x$ up to depth $v_2 = 2$.
- If $E_{2^k}$ yields constant base slope `7/8` for all $k=2..8$, you have **NOT** proved that `7/8` is an intrinsic invariant of `(Kodaira III, v(Δ)=6, f=5, Sw=3)` or a general graded filtration law! You may only have observed **2-adic formal-group / truncated-Eisenstein stability** inside a single narrow congruence disk around the CM curve $y^2 = x^3 - x$ ($j=1728$). Conversely, if the slope jumps at $k=2$ ($E_4$, $v_2(j-1728)=8$), you still cannot tell whether the jump comes from $v_2(j-1728)$ or from breaking a specific 2-adic square class in the 2-division polynomial.

### B. ONE Cheap Additional Control
Pair $E_{2^k}$ with **one odd-perturbed / quadratic-term-perturbed `(III, 6, 5, 3)` dyadic curve outside the $x^3 - x + 2^k$ congruence class**—specifically:
$$E_{\mathrm{ctrl}}: \quad y^2 = x^3 + 2x^2 - x \quad (\text{or } y^2 = x^3 - 3x + 4),$$
chosen to preserve exact `(Kodaira III, f_2 = 5, Sw_2 = 3)` while moving $j \not\equiv 1728 \pmod{16}$ *and* shifting the 2-division polynomial $3x^2 - 1 \mapsto 3x^2 + 4x - 1$ (or $3x^2 - 3$).
- **Discrimination:** If $E_{2^k}$ gives `7/8` *and* $E_{\mathrm{ctrl}}$ gives `7/8`, then `7/8` is genuinely a `(III, Sw=3)` / graded-ramification invariant. If $E_{2^k}$ gives `7/8` while $E_{\mathrm{ctrl}} \ne 7/8$, then `7/8` is a 2-adic congruence artifact of the $x^3 - x$ cluster, killing universal `(Kodaira, Sw)` graded formulas at $p=2$ in `< 5` minutes of SymPy/Magma-equivalent valuation checking.

---

## 4. Ruthless 20% Portfolio Rebalance Proposal

**Cut 20% from:**
1. **$-15\%$ from Strand B's immediate Lean `4.34.1` formalization** (`30% → 15%`): Demote Lean kernel formalization of the local Unit-Witness Lemma + 4-predicate unification from `P0` to `P1` (Strand E). The math of `da = (1+a)dlog(1+a)` over a valuation ring is elementary and already verified on paper; burning `Astra 6.2 max` + `Opus 5.5` Gate-B slots on it yields **zero information gain** on the global integer definition. Keep Strand B's `15%` strictly on the **local-to-global adelic witness gap** (`DiscLe`/`WeilOfDiscs` vs base-field graded `dlog`-cone).
2. **$-5\%$ from Strand C** (`15% → 10%`): Computing exact base slopes on $E_4$, $E_{2^k}$ ($k=2..8$), and $E_{\mathrm{ctrl}}$ is a bounded finite valuation-chart script (`< 30s` exact SymPy/Python + 1 audit), not a `15%` deep-reasoning sink.

**Redirect $+20\%$ into a New Explicit `P0` Sub-Strand (`Strand A2 / B2 Bridge — 20%`):**
- **"Archimedean–Adelic Positivity & Simultaneous Witness Obstruction Probe":**
  - **(12%) Quantitative Adelic Witness Obstruction Test:** Exact SymPy/rational computation on $E_0$ (`SI-02`), `277.a.277.1` (`SI-03`), and $\mathbb{P}^1$ (`SI-10`) measuring whether simultaneous global `dlog` witnesses at orders $m \in \{2g..8g\}$ can *ever* achieve `(1+\varepsilon)` slope without an independent archimedean Hodge-index / Arakelov curvature input, directly testing whether `Disc → Forms` (`#87/#88`) is purely an archimedean analytical inequality dressed in valuative `dlog` language (confirming **Rival 2** mathematically, not just operationally).
  - **(8%) `Dedekind` Join–Meet Cokernel & $\mathbb{F}_{7^r}$ Off-Diagonal Isolation:** Directly pit the open `Lane C` join–meet functoriality test $\operatorname{coker}(\pi^H \oplus \pi^{H'} \to \pi^{H\cap H'})$ (`SI-05`) against `W15R-6P2`'s Frobenius-free $\mathbb{F}_{7^r}$ mechanism to settle whether Analytic and Diophantine share *any* non-conservation structural lemma, or if **Rival 1 is provably dead**.
