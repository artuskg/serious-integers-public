# Wave 19 Flagship Frontier Problem Set (W19-6P2): Breaking the 4 Remaining Irreducible Chasms Across the 41-File Archive (`statements_only.tar`)

You are provided with the unmodified 41-file Lean 4 archive `statements_only.tar` (`346,624` bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). Work purely from first mathematical principles and exact literal inspection of the Lean statements inside `statements_only.tar` (do not assume any classical theorem holds at the archive's exact printed constants or definitions without proving it explicitly!).

Every proof, construction, counterexample, or obstruction must be **100% rigorous, self-contained, and verified with exact symbolic/rational arithmetic where applicable**. Explicitly separate **(List B) Proved Load-Bearing Claims** from **(List A) Open Technical Gaps / Unresolved Steps**, and emit a concise **Gate C Strength Ledger** mapping every proved arrow against the 6 canonical anchors (`ABC`, `Axiom D`, `ERH`, `Artin`, `Dedekind`, `GEOM`) with zero inflation of local/benchmark results into universal claims.

---

## Verified Starting Baseline (Use Directly — Do Not Re-Prove)

1. **Literal `BMY` (`BogomolovMiyaokaYau.lean`) $\Rightarrow$ Rational `ABC` & `Szpiro`:**
   - At a split node $uv = \pi^m$, the literal `IsDualising` cokernel of $\Omega^1_{R/A}$ has exact length $m$, so `nodeSum` records $m \log N\mathfrak p$ (resolving the relative-$\Lambda_W$ multiplicative-thickness blind spot).
   - Literal `BogomolovMiyaokaYau.lean` has already been proved to imply:
     - Rational `abc` at slope **`35/33 + \eta`** for every $\eta > 0$ (proved optimal within the class of 4-point Galois covers with rational parameter changes and separate cusp estimates),
     - Rational generalized Szpiro at slope **`71/11 + \eta`** (improving to **`70/11 + \eta`** when every multiplicative pole of $j$ outside $\{2,3\}$ has even order),
     - Regular $S_3$ and $D_4$ Parshin covers gave `(4/3, 17/2)` and `(11/9, 23/3)` respectively; a naive uniform `H/9` joint-cusp shortcut was refuted ($\alpha \le 109/1296 < 1/9$).
   - The unrestricted infimum of `abc` slopes implied by literal `BogomolovMiyaokaYau.lean` remains in **`[1, 35/33]`**, and for generalized Szpiro in **`[6, 71/11]`**.

2. **Literal `VojtaConjecture.lean` $\Rightarrow$ `EffectiveSubspace.lean` (Ranks `2, 3, 4` Closed; Rank `5` Wall):**
   - `VojtaConjecture` implies `EffectiveSubspace` with a computable height threshold and the printed normal-height bound `6400(1 + h_list)` in ranks **$n = 2, 3, 4$** (using the wonderful compactification discrepancy cancellation in arbitrary rank, plus the Gauss map for nonlinear exceptional surfaces in rank 4).
   - In **rank $n = 5$**, a surface with full Gauss rank can have identically zero second-jet discriminant, and an explicit developable cone satisfies the approximation premise at points whose least rational normal has height $\log t$; higher derivatives repaired 1-dimensional Gauss images, leaving **rank $n = 5$ and arbitrary rank $n \ge 5$** open.

3. **Critical-Line Artin Extraction Wall (`A_5` & $\mathrm{SL}_2(5)$):**
   - For every finite Galois extension $E/K$ and every finite-dimensional representation $\rho$, $L(s, \rho^{\otimes d}) / \zeta_K(s)^{a_{\rho,d}}$ is unconditionally entire for all sufficiently large $d$ (`d >= d_0`, via strict interiority of $\operatorname{reg}_G - \mathbf 1$ in the nontrivial cyclic entire-Hecke cone $B_{\mathrm{cyc}}$; exact $B_{\mathrm{full}}$ thresholds on $A_5$: `4, 4, 2, 1`; on $\mathrm{SL}_2(5)$ spin doublets `2a, 2b`: `12`).
   - Even **full monomial Weil explicit-formula positivity** (for all monomial Hecke $L$-functions) + Landau real-axis positivity + entirety of ALL stabilized tensor powers $F_d(s) = L(s, \rho^{\otimes d}) / \zeta_K(s)^{a_{\rho,d}}$ ($d \ge d_0$) forces all irreducible Artin orders to vanish **off** $\operatorname{Re} s = 1/2$, **YET on the critical line $\operatorname{Re} s = 1/2$ a simple pole still survives** in a synthetic Euler-product pseudo-Artin system (exact minimum compensating zero count at the same critical-line point: **`2`** for an $A_5$ triplet `3a`, **`1`** for an $\mathrm{SL}_2(5)$ spin doublet `2a`, **`2`** for $S_5$ `4-`, **`3`** for $S_5$ `5+`).

4. **Global Base-Change-Free `E^{12}` Faltings Height, Septic `FourTermEquation` ($N = 7$), & `ErdosSzemeredi`:**
   - For every elliptic curve $E/L$ over any number field $L$, **`d = 12` (`E^{12}/L`)** is the sharp least exponent for which the literal degree-1 fixed-field logarithmic height (`InLogLattice` in `LangSilvermanConjecture.lean`, with NO `⨅ (L'/L)` base-change quantifier!) equals **exact** `12 * relFaltingsHeight(E)` simultaneously at all finite and archimedean places (and over $\mathbb Q$, one single rational scalar and finite witness cover work at all primes with zero good-prime leakage).
   - In `FourTermEquation.lean`: $N = 8$ is excluded via a smooth genus-1 quartic, $N \ge 9$ follows from `VojtaConjecture`, and for the **septic $N = 7$**, plane sections have $g \ge 9$ and sieving excludes lifts through degree 7, elliptic torsion, and rational quotients of degree $< 22$ (first open quotient degrees: `14, 22, 56`).
   - In `ErdosSzemeredi.lean`: `ManyTerms` and asymmetric `ThreeSets` are equivalent at computable free constants, while `ErdosSzemeredi` sits completely isolated in the 41-file generator basis (`K_qual = 22`, `K_exact = 28`).

---

## Four Precision Attack Targets

### PART I — Breaking the `35/33` (`ABC`) and `71/11` (`Szpiro`) Barriers from Literal `BogomolovMiyaokaYau.lean`
Inspect the exact literal statement, hypotheses, constants, and `nodeSum` / `discriminant` / `c_1^2 \le 3 c_2` terms of `BogomolovMiyaokaYau.lean` inside `statements_only.tar`.
1. **Can literal `BogomolovMiyaokaYau.lean` imply rational `abc` at ANY slope strictly below `35/33` — ideally all the way to `1 + \eta` for every $\eta > 0$ — and rational generalized Szpiro strictly below `71/11` — ideally all the way to `6 + \eta`?**
   - Test explicit **non-Galois**, **iterated/tower Kodaira–Parshin**, **abelian-to-nonabelian**, and **higher-genus ramified fibrations** (e.g., Belyi / Kodaira–Parshin covers of the Legendre/Frey family branched only over $\{0, 1, \infty, \lambda\}$, or Mochizuki/Moret-Bailly/Szpiro/Miyaoka–Yau style surfaces with controlled wild bad fibres at $p = 2, 3$ and controlled `nodeSum`!).
   - **CRITICAL:** Do NOT hand-wave wild primes $p = 2, 3$ or the exact literal hypotheses of `BogomolovMiyaokaYau.lean`! Verify EVERY literal hypothesis (smoothness, semistability, genus, `IsDualising`, `nodeSum` vs `c_1^2`, archimedean Green/Arakelov term, exact coefficients!) directly against the Lean code in `BogomolovMiyaokaYau.lean`.
   - Either **prove a strictly sharper explicit slope** (`< 35/33` for `abc` and/or `< 71/11` for Szpiro — ideally `1 + \eta` and `6 + \eta`!) **OR** prove a sharp structural lower bound showing what literal clause of `BogomolovMiyaokaYau.lean` blocks reaching `1 + \eta` / `6 + \eta`!

### PART II — All-Rank `VojtaConjecture ⇒ EffectiveSubspace` (Closing Rank `n = 5` and Arbitrary Rank `n >= 2`)
Inspect the exact literal statements of `VojtaConjecture.lean` and `EffectiveSubspace.lean` inside `statements_only.tar`.
1. **Overcoming the Rank-5 Developable-Cone / Zero-Second-Jet Wall:**
   - Recall how `Vojta` implies the qualitative/effective Subspace Theorem in arbitrary rank via Ru–Vojta / Vojta's 1989 proof on blowups of $\mathbb P^{n-1}$ (or via **jet-space / higher-order Wronskian / projective-duality / Cayley–Chow / Schmidt-filtration induction on $\dim Z$**!).
   - Specifically address the exact obstruction found in Wave 18: a nonlinear surface $Z \subset \mathbb P^4$ (rank $n = 5$) with full Gauss rank and identically zero second-jet discriminant, plus the explicit developable cone whose least rational normal has height $\log t$.
   - Prove rigorously whether **literal `VojtaConjecture.lean`** (with its exact printed exceptional-set and height-bound clauses!) implies `EffectiveSubspace.lean` in **rank $n = 5$** AND in **EVERY rank $n \ge 2$** (with computable height threshold and explicit normal-height bound — check whether the printed bound `6400(1 + h_list)` holds in rank $\ge 5$ or needs a rank-dependent constant!), **OR** exhibit the exact literal clause in `VojtaConjecture.lean` that fails to supply the inductive projection / hyperplane-containment step at rank $n \ge 5$!

### PART III — Critical-Line Artin Extraction Beyond Monomial Weil Positivity (`A_5`, $\mathrm{SL}_2(5)$, & Multi-Field / Twist Rigidity)
Inspect `ArtinHolomorphy.lean`, `DedekindConjecture.lean`, and `ExtendedRiemannHypothesis.lean` inside `statements_only.tar`.
1. **Exact Anatomy of the Critical-Line Pole Witnesses:**
   - For $G = A_5$ (pole at $s_0 = \frac{1}{2} + it_0$ of `3a`, minimum `2` compensating zeros) and $G = \mathrm{SL}_2(5)$ (pole of `2a`, minimum `1` compensating zero), classify **ALL** feasible compensating zero-order vectors `(n_1, n_{3a}, n_{3b}, n_4, n_5)` (for $A_5$) and `(n_1, ..., n_{6s})` (for $\mathrm{SL}_2(5)$) that survive:
     (i) full monomial Weil positivity (all monomial Hecke $L$-functions holomorphic & non-negative order at $s_0$),
     (ii) all unconditionally entire stabilized tensor powers $F_d(s) = L(s, \rho^{\otimes d}) / \zeta_K(s)^{a_{\rho,d}}$ ($d \ge d_0$),
     (iii) Dedekind divisibility $\zeta_L / \zeta_K$ for every intermediate field $K \subseteq L \subseteq E$!
2. **Testing Stronger Global Analytic Constraints (Do ANY of Them Break the Critical-Line Pole?):**
   - Test **THREE** progressively stronger global analytic axioms beyond single-field monomial Weil positivity:
     - **(A) Simultaneous Cyclic/Solvable Base-Change Compatibility:** Requiring full monomial Weil positivity + stabilized tensor entirety across **ALL intermediate base fields** $M \subseteq E$ (i.e., restricting $G$ to every subgroup $H \le G$ and requiring compatibility of Artin $L$-functions under restriction/induction `L(s, Ind_H^G \psi) = L(s, \psi)`!). Does subgroup-tower restriction kill the compensating zero vectors on $A_5$ or $\mathrm{SL}_2(5)$?
     - **(B) Rankin–Selberg / Symmetric-Power Positivity & All-Twist Consistency:** Requiring that for every character $\chi$ of $G$, the completed Rankin–Selberg-type Dirichlet series $\log L(s, \rho \otimes \bar\rho)$ and twists $L(s, \rho \otimes \eta)$ by ALL grössencharacters / Dirichlet characters $\eta$ of $K$ satisfy positivity / zero-spacing / explicit-formula bounds (including Booker's test / prime-distribution discrepancy). Does a synthetic Euler-product pole model STILL survive, OR does multi-twist / Rankin–Selberg positivity force a sharp contradiction at $s_0 = \frac{1}{2} + it_0$?
     - **(C) Exact Separation Theorem:** State the sharpest provable boundary between **all purely linear/positivity/tensor-stabilization properties of $L$-functions** and **genuine `ArtinHolomorphy.lean`** (i.e., automorphic functoriality / Langlands–Tunnell / Khare–Wintenberger / Taylor modularity!).

### PART IV — Global `E^{12}` Height-to-Szpiro Obstruction, Septic `FourTermEquation` ($N = 7$), & `ErdosSzemeredi` Bridge
Inspect `LangSilvermanConjecture.lean`, `FourTermEquation.lean`, and `ErdosSzemeredi.lean` inside `statements_only.tar`.
1. **Can Base-Change-Free `E^{12}` Stabilization (`relFaltingsHeight_Q(E^{12}) = 12 * h_F(E)`) + Four-Lattice SES Yield Any New Global Inequality Toward `Szpiro`?**
   - Now that `relFaltingsHeight_Q(E^{12})` eliminates the `⨅ (L'/L)` base-change quantifier at every prime simultaneously (over $\mathbb Q$, with a single global scalar and finite witness cover!), prove sharply whether this global logarithmic presentation yields ANY nontrivial upper bound on $h_F(E) / \log N_E$ (or lower bound on `archSqNorm` vs `finLogNormSum`), **OR** pinpoint the exact global obstacle (e.g., why product-formula cancellation on a fixed curve `E^{12}` measures `h_F(E)` identically without constraining the ratio of bad-reduction discriminant to conductor — requiring a **varying-curve / Arakelov-surface intersection** inequality like `BMY` or `Vojta`!).
2. **Septic `FourTermEquation` ($N = 7$) Definitive Diagnosis:**
   - Read the exact equation in `FourTermEquation.lean` at $N = 7$. Recall the $N = 8$ counterexample was a smooth genus-1 quartic curve lying inside the four-term hypersurface, whereas for $N = 7$ every plane section has $g \ge 9$ and rational quotients of degree $< 22$ are excluded.
   - Determine whether the septic $N = 7$ surface/threefold in `FourTermEquation.lean` is **of general type (and hyperbolic modulo trivial/diagonal loci under `Vojta` / `BombieriLang`, hence closing $N = 7$!)** OR actually contains an explicit **hidden rational or elliptic curve** of degree $\ge 14$ (e.g. degree $14, 22, 56$, or a non-planar genus-0/1 curve!) — compute canonical bundle / $K_X$ / Chern numbers / low-degree curve search rigorously!
3. **`ErdosSzemeredi.lean` Cross-Archive Isolation Test:**
   - Inspect EVERY literal clause of `ErdosSzemeredi.lean`. Prove either a **genuine reduction** from one of the other 40 archive files (`VojtaConjecture`, `EffectiveSubspace`, `AbcInequality*`, `BombieriLang*`, `ExtendedRiemannHypothesis`) into `ErdosSzemeredi.lean` (even a single nontrivial clause or weaker exponent!), **OR** formulate a sharp mathematical separation argument (e.g., finite-subset additive-multiplicative incidence geometry over $\mathbb R / \mathbb C$ vs height-bounded algebraic varieties / $L$-functions!) explaining why `ErdosSzemeredi.lean` requires an independent combinatorial/incidence-geometry input outside the height-and-$L$-function core!

---

## Required Output Format
1. **Executive Verdict Table** (one line per Part I, II, III, IV with exact mathematical status: PROVED / REFUTED / SHARP OBSTRUCTION / OPEN).
2. **Complete Rigorous Proofs & Exact Computations** for Parts I–IV (with explicit Lean file & line citations into `statements_only.tar`).
3. **Universal Dual-List:**
   - **List A (Technical Uncertainties & Remaining Open Gaps)**
   - **List B (High-Impact Load-Bearing Proved Claims — each numbered and self-contained for independent cross-family verification)**
4. **Gate C Strength Ledger** (`ABC`, `Axiom D`, `ERH`, `Artin`, `Dedekind`, `GEOM`) + 1-sentence **Foundational Leverage** statement.
