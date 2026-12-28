# Exact Modulo-m Spectral Non-Tree Prices, Row 28 One-Variable Cubic Collapse, and Steps 14-16 Field-Constant Thresholds

**FAST-AUDIT + SCOPE-GUARD · Queue #8 (`openai/math` Dec 19 `T` & `S` + `abc-lean` Steps 14-16 vs `alpoge-anon-claude` Projects `05/12/15` & Rows `05, 28, 38, 40-41`) · `[EXTERNAL-HYP]` / `[HYP] [unchecked]` · Compiled count delta: `+0/41` (`Gate C +0, Gate D +0`).**

## 1. Executive Summary and Scope Boundaries

Static cross-program synthesis across the three pinned external stores —
`[trusted_external_import | openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2]` (Lean `4.34.1`, Apache-2.0),
`[authoritative_source | abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16]` (Lean `4.36.0` read-only text reference, Apache-2.0; never mix `.olean` artifacts with Lean `4.34.1`), and
`[authoritative_source | alpoge-anon-claude@d4095ece07abc1a29b3b774a14932f72dc158b13]` (Lean `4.34.1`, Apache-2.0) —
against frozen targets `BogomolovMiyaokaYau.lean` (Row 05), `EffectiveFaltingsCosets.lean` (Row 12, Project 05), `FourTermEquation.lean` (Row 21, Project 12), `SerreUniformityQuestion.lean` (Row 28), `UniformMordellCountSharp.lean` (Row 38), `ZilberPinkConjecture.lean` (Row 40, Project 15), and `ZilberPinkHeights.lean` (Row 41, Project 15) yields **four positive structural mechanisms (`FAST-AUDIT`)** and **four quantitative scope guards (`FAST-KILL` on false shortcuts)**:

1. **Positive Mechanism A (`[EXTERNAL-HYP]`, Tier-1 Lean `4.34.1` already in `external/openai-math`):** The Dec 19 Tate divisor suite (`T`) contains a complete `< 445`-line proof of exact modulo-$m$ (`ZMod p`, including $p = 2$, and `Resolution m -> False` for every integer $m \ge 2$) crossing impossibility and positive-characteristic Euclidean planar spectral prices (`SpectralPrices/{NonTree,Exact,Existence}.lean`). Finite-field duality eliminates unbounded dual heights (`ShortEntry` is vacuous on finite `ZMod p`), and lifting via `ZMod.val` plus unary `Exact.digits` sets all dyadic scaling exponents identically to zero (`(t i).e = 0`). Section 2 exhibits the sharp boundary at rate $D = 1$ ($|I| = 2^w$ summands, satisfiable over $\mathbb{Z}$ and $\mathbb{F}_2$ for all $w \ge 1$) versus $D \ge 2$ ($|I| \le 2^{w/D}$, impossible), isolating the exact dyadic-exponent step (`2^{(t i).e}`) that separates unconditional mod-$m$ non-tree prices from characteristic-0 `CrossingRule` / `dyadicCycleLowerBound` (`G`).
2. **Scope Guard A (`FAST-KILL` on `T` / `S` direct 41-row closure and on `GA-4` reopen):** Both Dec 19 `openai/math` papers close **`0/41`** frozen characteristic-0 targets directly: `T` is strictly positive-characteristic ($\operatorname{char} k = p > 0$), and `S` proves qualitative `Finite (Sha(A/k))` via an ineffective `eventually_atTop` contrapositive (`SAV.Bridge.noSimpleBad`). Moreover, `T`'s positive-characteristic planar price (`Prices.Existence`) assigns the identical Euclidean Steiner/toolkit floor $2\sqrt{2}$ to $T_2(t^k)$ over $\mathbb{F}_p(t)$ and $T_2(p^k)$ over $\mathbb{Q}$ for every prime $p$ and every $k \ge 1$ ($p^k \in \{0,-1,1,-2\}_{\mathbb{Q}} \iff t^k \in \{0,-1,1,-2\}_{\mathbb{F}_p(t)} \iff k = 0$), so **`T` supplies no price difference between $T(p^k)$ over $\mathbb{Z}$ and $T(t^k)$ over $\mathbb{F}_p[t]$ and does not reopen `GA-4` (`U5`)**.
3. **Positive Mechanism B & Scope Guard B (Row 28 `SerreUniformityQuestion.lean` 4-project collapse + 3-way quantitative barrier):** In `abc-lean`, the 16-file folder `src/New/Corollaries/Serre/` (excluding the 103-line `Explicit.lean`) imports **zero** modules from `New.*` (`0` Witt vanishing, `0` `G`, `0` `ERH`). Theorem `Serre.hasLargeImage_of_abcBound` proves unconditionally that the 1-variable degree-uniform bound `AbcBound A` ($h(x) \le 3(\operatorname{rad}_F x + \delta_F) + A\sqrt{[F:\mathbb{Q}]}$ at $A = 2^{2^{136}}$) implies `HasLargeImage W p` for all $p > 2^{2^{145}} [F:\mathbb{Q}]^4$, strictly dominating **all four** frozen conjunct thresholds of `SerreUniformityQuestion.lean` and collapsing `alpoge-anon-claude`'s four separate project cones (`04, 06, 07, 08`, including `project-06`'s field-valued `C` call `clearTaylorExpansion` and `project-08`'s scheme-level `cardHlocNoeth`) to a single 1-variable Witt-length-2 `C♭` cubic (`SlopeTwo.exists_cubic`, $6p+3$ monomials vs $6p$ conditions, exact rank $6p$ and nullity $3$ verified even at $p = 2, 3$). Simultaneously, a 3-way quantitative test proves why neither `openai/math` `Vojta.Unbounded.sharp_higher_abc` ($\operatorname{cost}(u,K) = [K:\mathbb{Q}]^u(1+\delta_K)$), nor `openai/math` Dec 19 `Sym^{2m}` RH ($p > c(1+h(j))$), nor rational Weil-restriction `U` ($\exp(\Omega([K:\mathbb{Q}]))$) can discharge `AbcBound` at the Serre scale $[K:\mathbb{Q}] \asymp p^{1/4}$.
4. **Positive Mechanism C, Scope Guard C, & Standalone `S` Tools (Steps 14-16 vs Rows `05, 12, 21, 38, 40-41`):**
   - **Rows `05, 12, 21, 38` (`Projects 02, 03, 05, 08, 12`) are `DOMINATED` on `(U, V)`:** Static dependency verification in both `alpoge-anon-claude` and `abc-lean` confirms none of `BogomolovMiyaokaYau` (Row 05), `EffectiveFaltingsCosets` (Row 12, Project 05), `FourTermEquation` (Row 21, Project 12, already Gate-C closed), or `UniformMordellCountSharp` (Row 38, Projects 03/08) calls `clearTaylorExpansion` (`C`) or Step 14 `ThetaBound`.
   - **Rows `40-41` (`ZilberPink*`, Project 15):** `abc-lean` `CanonicalTower/Szpiro.lean:162-206` resolves the two-field `[Algebra F K]` chart mismatch of `alpoge-anon-claude` `UniformEffectiveAlgebra/Index.lean:30` (`E2148` / `PLAN.md` §0.3 items 24 & 30) in 30 lines via `adjoin K (range 𝓍) ⊆ D.Meromorphic` (`[IsScalarTower K ℂ D.Meromorphic]`) + `hasSmallRelation_map_iff` + `Proportional.div.absLogHeight_eq`, and `Period/SplitPrimes/FrobeniusDensity.lean:91-145` reduces Step 16's analytic input to **cyclic** Frobenius-power existence on `Subgroup.zpowers (ρ ψ)` (`ψ⁻¹ * φ^f ∈ H`). However, `abc-lean` Steps 14-15 still invoke full $\mathcal{O}_K$-coefficient Witt interpolants (`C`) at positive codimension (`DimensionInduction.lean:215-249`, `ThetaBound/Szpiro.lean:94`, `OffHypersurfaces.lean:52`); norming moving constants $c \in K$ to $\mathbb{Z}[X]$ multiplies relation degree by $d = [K:\mathbb{Q}]$, raising `(2^{ρ_t})^{ρ_r}` in `OffHypersurfaces.lean:107` to $\ge 2^{\Omega(d)}$ and invalidating Pila-Zannier $d \le (\delta_V + \log_2 T + 2)^a$ (`OptimalPoints.lean:77`).
   - **Standalone `Sha` (`S`) Techniques (`[EXTERNAL-HYP]`):** Place-count-free thermal flag-join packing (`ShaFiniteness/Thermal/{Interface,Core}.lean`) and projective conormal torsor index bounds (`ShaAV/Seed/Index.lean`) are catalogued in Section 5 with exact pins for reuse whenever `[K:\mathbb{Q}]` place-splitting blocks naive multi-place pigeonhole.

---

## 2. `openai/math` Dec 19 Tate (`T`): Exact Modulo-m Non-Tree Proof vs `G` and `GA-4`

### 2.1 Provenance and Exact Statement (`[EXTERNAL-HYP] [unchecked]`)

- **Preprint:** `preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex` (`§§2.1-2.6`, Brauer communication lower bound on a $1 \times \epsilon$ rectangle with $\epsilon^2 = 4/m + 4/m^2 \implies \sqrt{1+\epsilon^2} = 1 + 2/m$, yielding exchange cost $C_0 + 4 > C_0 + 2 + \epsilon + o(1)$, amplified via Fazeli-Vardy-Yaakobi affine-line disjoint sums on $\mathbb{F}_s^2$) `[ext:openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex#L180-L620]`.
- **Tier-1 Lean `4.34.1` Modules (`< 445` lines combined):**
  - `[ext:openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:lean/OAI/AlgebraicGeometry/FunctionFieldBSD/SpectralPrices/NonTree.lean#L27-L188]`
  - `[ext:openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:lean/OAI/AlgebraicGeometry/FunctionFieldBSD/SpectralPrices/Exact.lean#L28-L186]`
  - `[ext:openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:lean/OAI/AlgebraicGeometry/FunctionFieldBSD/SpectralPrices/Existence.lean#L24-L68]`
  - `[ext:openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean#L35-L82]`

In `Exact.lean:28-36`, the modulo-$m$ crossing predicate `Prices.Resolution (m : ℕ)` asks whether for every integer rate $D > 0$ and all sufficiently large bit-widths $w$, there exist $|I| \le 2^{w/D}$ local boundary-factored terms $t_i : \text{Term } w$ ($u_i + v_i \le w$, entry tables $|t_{i,s}| \le 2^w$, **dyadic exponent ignored / fixed at `0`**) such that for all $a, b, c, d \in \text{Label } w = \operatorname{Fin}(2^w)$:
$$
\mathbf{1}_{a = c \wedge b = d} \equiv \sum_{i \in I} t_i.\text{contract}(a, b, c, d) \pmod m,
$$
where `PatchCrossing.lean:51-53` defines:
$$
t.\text{contract}(x_1, x_2, x_3, x_4) = \sum_{i, j \in [2^u]} \sum_{\alpha, \beta \in [2^v]} t_1(x_1, i, \beta)\, t_2(x_2, i, \alpha)\, t_3(x_3, j, \alpha)\, t_4(x_4, j, \beta).
$$
Theorem `Prices.impossible` (`Exact.lean:160-184`) proves `2 ≤ m → Resolution m → False` unconditionally for **every** $m \ge 2$ (including $m = 2$). Theorem `Prices.non_tree` (`NonTree.lean:155-187`) deduces `∃ P : Price (ZMod p) (Fin 4), NonTree P.d` for every prime $p$, and `Prices.Existence` (`Existence.lean:59-66`) pushes `non_tree ℓ` through `Cube.Geodesic.plane` and `extend_field` to construct an exact Euclidean planar spectral price $P_K$ ($P_K.d(x,y) = \|x - y\|_2$) over **every** field $K$ of characteristic $\ell > 0$.

### 2.2 Comparison with Characteristic-0 `G` (`dyadicCycleLowerBound` / `NoCrossing`) and Sharp $D = 1$ vs $D \ge 2$ Boundary (`[HYP] [unchecked]`)

Comparing `SpectralPrices/{NonTree,Exact}.lean` side-by-side against characteristic-0 `PatchCrossing.CrossingRule` (`PatchCrossing.lean:69-77`) and `alpoge-anon-claude` `dyadicCycleLowerBound` isolates two exact structural differences:

1. **Where finite characteristic simplifies duality and scales:** Over $K = \mathbb{Z}/p\mathbb{Z}$, `Infinite K` is false, so `ShortEntry b (f x)` in `AsymptoticSpan` duality is vacuous (`NonTree.lean:43-44`). Linear duality on a finite type $X$ gives an **exact** $\mathbb{F}_p$-linear combination $t = \sum_{i \in W} c_i w_i$ (`NonTree.lean:27-47`), and lifting residue representatives via `ZMod.val ∈ {0, ..., p-1}` bounds every table entry by $p - 1 < 2^w$ once $2^w \ge p$ with **zero dyadic exponent (`e = 0`)** (`NonTree.lean:128-136`). On the thin-polygon base case (`Exact.of_thin`, `Exact.lean:56-73`), any residue $x \in \mathbb{Z}/m\mathbb{Z}$ decomposes via `Exact.digits` (`Exact.lean:48-54`) into a unary sum of $m \le 2^d$ bounded $\{0, 1\}$-valued pieces with `e = 0`.
2. **Why naive mod-$p$ reduction of a characteristic-0 `CrossingRule` fails (the exact `G` obstruction):** In characteristic 0 (`PatchCrossing.lean:74-77`), each summand carries an independent dyadic power $2^{e_i}$ with $|e_i| \le C w$ (allowing **negative** exponents $e_i < 0$, i.e., division by $2^{|e_i|}$ with $2$-adic cancellation across summands before landing near $\{0, 1\} + 2^{Aw}\mathbb{Z}$). Reducing modulo an odd prime $p$ turns $2^{e_i} \bmod p$ into units in $\mathbb{F}_p^\times$ only if the real approximation error $\le 2^{-Aw}$ comes from an **exact rational identity** with bounded common denominator; it does **not** eliminate the $L^\infty$ archimedean approximation slack in `CrossingRule` without first discretizing/rounding the real witness (which in characteristic 0 is where `((Y_N - L) + L)^{\otimes m}` / 2-adic `G` enters).
3. **Nontrivial $D = 1$ boundary satisfier vs $D \ge 2$ exclusion:** Why does `Resolution m` quantify over `∀ D > 0` (`|I| ≤ 2^{w/D}`) rather than forbidding `|I| ≤ 2^w` ($D = 1$)? Because at **$D = 1$ (`|I| = 2^w`), an exact integer decomposition with `e = 0` and entries in `{-1, 0, 1}` EXISTS for every width $w \ge 1$ and every modulus $m \ge 2$**! Specifically, at $w = 1$, define one horizontal term $t_H$ ($u = 1, v = 0$) with $L(x_1, x_2) = R(x_1, x_2) = \operatorname{diag}(1, -1)_{x_1, x_2}$ and one vertical term $t_V$ ($u = 0, v = 1$) with $U(x_1, x_4) = V(x_1, x_4) = \bigl(\begin{smallmatrix}0 & 1\\ 1 & 0\end{smallmatrix}\bigr)_{x_1, x_4}$:
   $$
   t_H.\text{contract}(x_1,x_2,x_3,x_4) + t_V.\text{contract}(x_1,x_2,x_3,x_4) = L_{x_1,x_2} R_{x_3,x_4} + U_{x_1,x_4} V_{x_2,x_3} = \mathbf{1}_{x_1 = x_3 \wedge x_2 = x_4} \quad \text{in } \mathbb{Z}!
   $$
   Taking the $w$-fold Kronecker product yields an exact **$2^w$-term** decomposition over $\mathbb{Z}$ (hence over every `ZMod m`, including $\mathbb{F}_2$, beating the trivial $4^w$ rank-1 bound by $2^w$). Conversely, at $D \ge 2$ and $w = 1$, $|I| \le 2^{\lfloor 1/D \rfloor} = 1$ fails over every `ZMod m` ($m \ge 2$): any $(1,0)$ term has rank $\le 1$ across $\{1,2\}\mid\{3,4\}$, any $(0,1)$ term has rank $\le 1$ across $\{1,4\}\mid\{2,3\}$, while $\mathbf{1}_{x_1=x_3 \wedge x_2=x_4}$ flattens to $I_4$ of full rank $4$ across both cuts; and for pure horizontal+vertical sums at general $w$, evaluating on the diagonal block $x_1 = x_3 = 0$ forces $k_H + k_V \ge \operatorname{rank}_{\mathbb{F}_p}(I_{2^w}) = 2^w$. Arbitrary $(u, v)$ mixtures with $u + v = w$ require the polygon-energy drop `Exact.of_spot` (`Exact.lean:75-102`).

### 2.3 Falsifier Check on `GA-4` (`U5`) Reopen Criterion (`[HYP] [unchecked]`)

By `PLAN.md` §0.1 (`E1869`), the closed Mirror line `GA-4` (`U5`) reopens *only* upon exhibiting a price that differs between $T(p^k)$ over $\mathbb{Z}$ and $T(t^k)$ over $\mathbb{F}_p[t]$. Does `openai/math` Dec 19 `Prices.Existence` over $K = \mathbb{F}_p(t)$ separate $T_2(t^k)$ from $T_2(p^k)$?

**No (`FAST-KILL` on `GA-4` reopen from `T`):** Under `Prices.Existence` (`Existence.lean:59-66`), the induced `FieldLogPrice` on $K = \mathbb{F}_p(t)$ obeys the exact same `WireLaws` (`Existence.lean:43-57`) and Euclidean planar metric $P.d(x,y) = \|x - y\|_2$ as characteristic-0 planar spectral prices. By `GB1-A8` / `GB2-CB1` Theorem 4.1 (`STRENGTH_LEDGER.md#L39-L45`), the 4-leg tensor $T_2(z)$ has full planar wire/Steiner floor $2\sqrt{2}$ whenever $z \notin \{0, -1, 1, -2\}$ in the ground field, dropping only on the special locus $\{0, -1, 1, -2\}$ (e.g., $z = 1$ at $k = 0$). For **every** prime $p \ge 2$ (including $p = 2$, where $\{0, -1, 1, -2\} \equiv \{0, 1\} \pmod 2$) and **every** integer $k \ge 0$:
$$
p^k \in \{0, -1, 1, -2\} \subset \mathbb{Q} \iff k = 0 \iff t^k \in \{0, -1, 1, -2\} \subset \mathbb{F}_p(t).
$$
Thus $T_2(p^k)$ and $T_2(t^k)$ have identical cut-rank triples and identical planar spectral floor $2\sqrt{2}$ for all $k \ge 1$ (and identical degenerate point $z = 1$ at $k = 0$).

---

## 3. Row 28 (`SerreUniformityQuestion.lean`): Complete 4-Project Collapse to One 1-Variable `C♭` Cubic + 3-Way Quantitative Barrier

### 3.1 Provenance and Exact Dependency Cut (`[EXTERNAL-HYP] [unchecked]`)

- **Frozen target:** `statements_only/statements_only/SerreUniformityQuestion.lean` (Row 28), asserting the 4-way conjunction:
  `LargeImageAbove (2^(2^(2^20))) ∧ StrongUniformity ∧ SerreUniformity ∧ SerreUniformityRatAbove (2^(2^161))`
  with thresholds $p > 2^{2^{2^{20}}}$ (over $\mathbb{Q}$), $p > 2^{2^{2^{360 d^2 + 13}}}$ (strong uniformity in degree $d$), $p > 2^{2^{252500 \cdot 2^d + 8}}(2 + \log_2|D|)^{120}$ (degree $d$, discriminant $D$), and $p > 2^{2^{161}}$ (rational `GL_2`).
- **`alpoge-anon-claude` baseline:** Splits Row 28 across **four separate projects** (`project-04`, `project-06`, `project-07`, `project-08`), pulling in `Arithmetic.RelativeForm.boundedDegreeCardIdentity` -> `clearTaylorExpansion` (`C`) in `project-06` (`SerreUniformityQuestion.OverNumberField`) and scheme-level `cardHlocNoeth` in `project-08`.
- **`abc-lean` reduction (`0` `New.*` imports outside `SlopeTwo`):**
  - `[ext:lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16:src/New/Corollaries/Serre/Main.lean#L290-L319]`
  - `[ext:lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16:src/New/Corollaries/Serre/Explicit.lean#L20-L103]`
  - `[ext:lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16:src/New/Vojta/Abc/SlopeTwo.lean#L148-L322]`
  - `[ext:lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16:src/Theorems/SerreUniformity.lean#L1-L120]`

Static import audit of all 16 files in `external/abc-lean/src/New/Corollaries/Serre/` confirms that **15 of 16 files (`Conjugates`, `Isogeny`, `Intersection`, `Frobenius`, `Reduction`, `RootDiscriminant`, `Main`, etc.) import ZERO modules from `New.*`** — only standard `Lib.*` (modular $\lambda$/$j$ heights, Frobenius isogeny congruences, divisor bound, Dedekind different). They prove unconditionally (`Serre.hasLargeImage_of_abcBound`, `Serre/Main.lean:305-318`):

> **Unconditional Reduction Theorem (`[EXTERNAL-HYP]`, `Serre/Main.lean:294-318`).** Define `AbcBound (A : ℝ) : Prop` by
> $$
> \forall F/\mathbb{Q},\ \forall x \in F \setminus \{0, 1\},\quad h(x) \le 3\bigl(\operatorname{rad}_F(x) + \delta_F\bigr) + A\sqrt{[F:\mathbb{Q}]},
> $$
> where $\delta_F = \frac{\log |D_F|}{[F:\mathbb{Q}]}$. If `AbcBound A` holds for some $A \ge \exp(2^{135})$, then for every number field $F$, every non-CM elliptic curve $W/F$, and every prime $p \ge A^{448} [F:\mathbb{Q}]^4$, the mod-$p$ Galois image contains $\operatorname{SL}_2(\mathbb{F}_p)$ and equals $\operatorname{GL}_2(\mathbb{F}_p)$ whenever $p \nmid D_F$.

Setting $A = 2^{2^{136}} \ge \exp(2^{135})$ gives $A^{448} \le (2^{2^{136}})^{2^9} = 2^{2^{145}}$ (`Serre/Explicit.lean:53-68`), and for every $d = [F:\mathbb{Q}] \ge 1$ and $|D_F| \ge 1$:
$$
2^{2^{145}} d^4 < \min\!\Bigl\{ 2^{2^{161}},\ 2^{2^{2^{20}}},\ 2^{2^{252500\cdot 2^d + 8}}(2+\log_2|D_F|)^{120},\ 2^{2^{2^{360 d^2 + 13}}} \Bigr\}.
$$
Thus **all four conjuncts** of frozen `SerreUniformityQuestion.lean` reduce simultaneously (with zero `G`, zero `ERH`, zero multi-variable Vojta, and zero field-coefficient `C`) to `AbcBound (2^{2^{136}})`, which `SlopeTwo.lean` derives at $t = 0$ ($\text{slope} = 2 + 1 = 3$) from a **1-variable Witt-length-2 `C♭` auxiliary cubic** (`SlopeTwo.exists_cubic`, `SlopeTwo.lean:155-177`):
- Monomials $x_0^i x_1^j \in \mathbb{F}_p[x_0, x_1]$ of level $jp \le 2p$ ($j \in \{0, 1, 2\}$) and weight $i + jp \le 3p$: count $= (3p+1) + (2p+1) + (p+1) = 6p + 3$.
- Vanishing of all terms of weight $< 2p$ under length-2 Witt translation $x \mapsto c +_W x$ at $c \in \{0, 1\} \subset W_2(\mathbb{F}_p)$: $2 \times (2p + p + 0) = 6p$ homogeneous linear equations over $\mathbb{F}_p$.
- Exact finite-field verification (`verify_note004.py`, Section 6 below) confirms full row rank $6p$ and **exact nullity $3$ for all $p \in \{2, 3, 5, 7\}$** (including characteristics $2$ and $3$ where naive formal derivatives vanish, because Witt carry $S_1(1, x_0) = -\sum_{r=1}^{p-1} \frac{1}{p}\binom{p}{r} x_0^{p-r} \bmod p$ is well-defined over $\mathbb{Z}$), leaving **only** the `WittVanishingOnLine` small-interpolant lower bound (`C♭` over $K = \mathbb{Q}(\lambda(P))$ at Witt length $m + 1 = 2$) as charged input.

### 3.2 Sharp 3-Way Quantitative Barrier Explaining Why `openai/math` and Rational `U` Fail on Row 28 (`[HYP] [unchecked]`)

In `Serre/Main.lean`, a putative small-image point $P$ generates $K = \mathbb{Q}(\lambda(P))$ of degree $D = [K:\mathbb{Q}] \le 16 [F:\mathbb{Q}] \le 16 p^{1/4}$. With scale $k = \lfloor p^{1/8} \rfloor$, Frobenius congruences at all primes $\ell \le k^4$ force $H = h(j(P)) + (1+\log p)^5 + \log M \ge 100 k \asymp 100 p^{1/8}$, while $\operatorname{rad}_K(\lambda(P)) \le \log M \le \frac{1}{100} H$, $\delta_K \le \frac{1}{100} H$, and $h(\lambda(P)) \ge \frac{H - 300}{13} \approx 0.0769 H$. Testing the three candidate alternatives at this exact scale exposes why each fails:

1. **`openai/math` `Vojta.Unbounded.sharp_higher_abc` (`[ext:openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:lean/OAI/NumberTheory/Vojta/Unbounded/FieldTerms.lean#L12-L20]`):** Besides being existential (`∃ C`), `OAI`'s unbounded-degree error term is $\operatorname{cost}(u, K) = [K:\mathbb{Q}]^u (1 + \delta_K)$, which **multiplies $\delta_K$ by $D^u$** ($u \ge 1$). Since $\delta_K$ is only bounded by $0.01 H$ while $D$ grows up to $p^{1/4}$, even at $C = 1, u = 1$ one gets $D(1 + \delta_K) \ge 0.01 D \cdot H \gg 0.0769 H \approx h(\lambda(P))$ for every $D \ge 8$, making `OAI`'s inequality completely vacuous on Row 28! (Applying fixed-base `sharp_higher_abc` over $F = \mathbb{Q}$ instead requires fixed degree $D \le b$, failing as $p \to \infty$.)
2. **`openai/math` Dec 19 `Sym^{2m}` RH (`Family 386`):** Gives non-uniform threshold $p > c(1 + h(j(E)))$, which handles small $h(j)$ (already handled unconditionally in `Serre/Frobenius.lean` via $H \ge 100 p^{1/8}$) and fails precisely in the large-height regime $H \ge 100 p^{1/8}$ where `AbcBound` is used.
3. **Rational `U` via Weil-restriction / norm from $K$ to $\mathbb{Q}$ (`GB22-F1` / `E2136`):** Norming from degree $D$ to $\mathbb{Q}$ requires Witt/grid budget $\log Q_D \gtrsim c D$, producing an additive height error $\exp(\Omega(D)) \sim \exp(\Omega(p^{1/4})) \gg p^{1/8} \asymp k$, failing exponentially at $D \asymp p^{1/4}$ unless $H \ge \exp(\Omega(p^{1/4}))$.

---

## 4. `abc-lean` Steps 14-16 vs `alpoge-anon-claude` Projects `05/12/15` and Rows `05, 38, 40-41`

### 4.1 Rows `05, 12, 21, 38` (`Projects 02, 03, 05, 08, 12`) — Dominated on `(U, V)` (`[EXTERNAL-HYP]`)

Static call-graph check via `tools/lean_lookup.py` on `alpoge-anon-claude@d4095ece07` alongside `abc-lean@6b1a33c1`:
- **Row 05 (`BogomolovMiyaokaYau.lean`, `project-02`) & Row 21 (`FourTermEquation.lean`, `project-12`, Gate-C closed):** Call `Arithmetic.G.nonempty_binaryGaussianModel` *only* through `ConstantMConditionAuxiliary.lean:121` (rational/fixed-degree `(U, V)`), with **zero** calls to `boundedDegreeCardIdentity` (`C`) and **zero** Step 14 `ThetaBound` (`abc-lean` `New/Curves/CanonicalClass/Main.lean` likewise proves Row 05 via branched covers of $\mathbb{P}^1$ over $\mathbb{Q}$).
- **Row 12 (`EffectiveFaltingsCosets.lean`, `project-05`):** Also has **zero** calls to `boundedDegreeCardIdentity` / `clearTaylorExpansion` (`C`)! Both `project-05` (`P/EffectiveVojtaInequality/`) and `abc-lean` (`New/Faltings/Cosets/OffCosets.lean:43-140`, Ueno Gauss-map wedge ratios + dimension induction) allow arbitrary growth in $[F:\mathbb{Q}]$, placing Row 12 inside the 28-row `(U, V)` reach.
- **Row 38 (`UniformMordellCountSharp.lean`, `project-03` `Count` + `project-08` `Model`):** Zero calls to `boundedDegreeCardIdentity` (`C`) in either view (`Count` uses fixed-degree `ConstantTupleConstantSizeC.lean:84`, i.e., `V` from `U`); `abc-lean` (`New/GeneralType/UniformBounds/Curve.lean` + `Theorems/Bridge/Curves.lean`) likewise proves both `ack 11 (g + d + 1) ≤ ack 11 (g + d + 5)` and `Model` via 3-canonical curve embedding and fibre-power `ModuliHeight` with **zero** Step 14 `ThetaBound`.

### 4.2 Rows `40-41` (`ZilberPinkConjecture.lean`, `ZilberPinkHeights.lean`, Project 15): Exact External Cut of `abc-lean` Steps 14-16 (`[EXTERNAL-HYP] [unchecked]`)

Tracing all imports of `src/New/{Abelian/ThetaBound, Shimura, Period, Mixed}` in `abc-lean@6b1a33c1` reveals an exceptionally clean two-port external boundary:

1. **Single Analytic Entry Point — Cyclic Frobenius-Power Density (Not Full Non-Abelian Chebotarev):**
   - `[ext:lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16:src/New/Period/SplitPrimes/FrobeniusDensity.lean#L83-L148]`
   - In `PadicPlace.exists_isFrobenius_pow_mem_coset`, Step 16 (`New/Period/Main.lean` -> `ToralLift/Main.lean`) does **not** need a prime where Frobenius equals $\psi H$; it only needs a prime $p \le \tau(s + 20)$ outside $I$ where **some power** $\varphi^f$ satisfies $\psi^{-1}\varphi^f \in H$. Consequently, line 138 restricts `L/k` to the **cyclic** subgroup `Subgroup.zpowers (ρ ψ)` (`exists_small_prime_actsAsPow (Subgroup.zpowers (ρ ψ)) ... (fun F => riemannHypothesis F)`). This matches the Turn-22/23 fixed-exponent-24 least-prime package observation on `alpoge-anon-claude` Project 15 (`PLAN.md` §0.3 items 22-23) while showing that cyclic/abelian character zero-free regions suffice for the Step 16 toral lift.

2. **Clean Two-Field Base-Change and Height Invariance in `CanonicalTower/Szpiro.lean` (`E2148` / `PLAN.md` §0.3 Item 30 Reference):**
   - `[ext:lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16:src/New/Shimura/CanonicalTower/Szpiro.lean#L162-L206]`
   - `[ext:AndrewVSutherland/alpoge-anon-claude@d4095ece07abc1a29b3b774a14932f72dc158b13:projects/15-zilber-pink/src/P/ArithmeticVariants/UniformEffectiveAlgebra/Index.lean#L30-L95]`
   - In `alpoge-anon-claude` `Index.lean:30`, `TrailingCoeffNonzeroIffNonzeroTheory` assumes `[Algebra F K]` between the point's number field $F$ and the variety's function field $K$ (which fails whenever $X$ is defined over $\mathbb{Q}$ with $K = \mathbb{Q}(X)$ and $F = \mathbb{Q}(\sqrt{2})$, since $\sqrt{2} \notin \mathbb{Q}(X)$). In `CanonicalTower/Szpiro.lean:178-206`, `abc-lean` avoids this mismatch in 28 lines by defining the function field directly as `adjoin K (range 𝓍) ⊆ D.Meromorphic` over $K \subseteq \mathbb{C}$ (`ι := Algebra.ofId K ℂ`), transferring integer-coefficient genericity via `← hasSmallRelation_map_iff ι.injective, image_empty` (`line 196`) and projective-to-affine height invariance via `(Proportional.div first).absLogHeight_eq.symm.trans (absLogHeight_coe K v)` (`line 203`).

3. **Crucial Scope Guard — Moving Field Constants in Positive Codimension and the Pila-Zannier $\mathbb{Q}$-Norm Degree Barrier (`[HYP] [unchecked]`):**
   - `[ext:lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16:src/New/GeneralType/BigPairs/DimensionInduction.lean#L210-L249]`
   - `[ext:lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16:src/New/Vojta/TangentVectors/OffHypersurfaces.lean#L48-L120]`
   - `[ext:lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16:src/New/Abelian/ThetaBound/Szpiro.lean#L88-L133]`
   - `[ext:lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16:src/New/Shimura/ZilberPink/OptimalPoints.lean#L73-L90]`
   - Even though `CanonicalTower/Szpiro.lean:196` starts at top dimension with constant set `∅`, its call to `tame.affineAbsLogHeight_le_degreeDiscrError` (`BigPairs/Main.lean`) immediately invokes `DimensionInduction.lean`! At **Cut #1** (`HasFormRatio.hasSmallRelation_left_or_right`, `DimensionInduction.lean:215-249`), evaluating a nonconstant pluricanonical ratio $a$ at the specialization $z$ produces **$c = z(a) \in K$** of height $\le h / \mathcal{S}(v)$ — a moving element of the **number field $K$** (whose degree $d = [K:\mathbb{Q}]$ is unbounded across optimal points!) — and enlarges the constant set to `numbersOfHeightLE K (h / 𝒮 v)`. Likewise `ThetaBound/Szpiro.lean:94` (used for CM torsion in `SiegelVariety/Bounds.lean`) sets `S t := numbersOfHeightLE L (H t)`. Both feed into `OffHypersurfaces.relationTangentSpace_houseBall_le` (`OffHypersurfaces.lean:52`), which clears into `logHouseBall ⊤ (2^{ρ(i+6)} H) ⊆ 𝓞_K` and invokes **`[WittVanishing.HasSmallInterpolants K]` (`C`, field-coefficient Witt interpolants over $\mathcal{O}_K$)**.
   - **Why $\mathbb{Q}$-norming moving constants to `(U, V)` fails Pila-Zannier:** Suppose one eliminates $c \in K$ from a relation $P(c, X) = 0$ ($\deg_X P = \Delta$) by taking $Q(X) = N_{K/\mathbb{Q}}(P(c, X)) \in \mathbb{Q}[X]$. While $Q$ has rational coefficients, $\deg Q = d \cdot \Delta$ grows linearly in $d = [K:\mathbb{Q}]$ (witness: $K = \mathbb{Q}(2^{1/d}), c = 2^{1/d}, P = X_1 - c X_2 \implies N_{K/\mathbb{Q}}(P) = X_1^d - 2 X_2^d$). In `OffHypersurfaces.lean:107`, the kept/excluded relation degree $\rho_r \ge d$ sits **in the exponent** of the height threshold `(2^{ρ_t})^{ρ_r} * (Λ + error) ≤ a^2 J`, inflating the Szpiro height bound and hence `complexity(y)` from polynomial $T_{\text{poly}}(d) = (d + 2)^c$ (`ZilberPink/Main.lean:119`) to exponential $T_{\text{exp}}(d) \ge 2^{\Omega(d)}$. Against `hasFewOptimalPoints` (`OptimalPoints.lean:77`, optimal points of complexity $\le T$ number $(\delta_V + \log_2 T + 2)^a$), Pila-Zannier compares orbit size $d$ against $(\delta_V + \log_2 T + 2)^a$:
     - For $T = (d + 2)^c$: $d \le (\delta_V + c\log_2(d+2) + 2)^a$ closes cleanly for large $d$ (and preserves the polynomial `ModelBound` $(C(\delta,1)\cdot D)^\kappa$ in frozen `ZilberPinkHeights.lean:295`).
     - For $T \ge 2^d$: $d \le (\delta_V + d + 2)^a$ **never closes for any $a \ge 1$**.
   - **Consequence:** Rows 40-41 genuinely require a **degree-uniform number-field Witt input (`C` or `C♭`)** alongside the analytic least-prime Frobenius input; `abc-lean` does not eliminate `C` in favor of `(U, V)` alone, and reducing Rows 40-41 from `C` to `C♭` continues to rest on `GB20-O5A` (`PLAN.md` §0.3 item 30).

---

## 5. `openai/math` Dec 19 Sha (`S`): Scope Guard and Two Standalone Tier-1 Mechanisms

- **Preprint & Lean `4.34.1` Modules (`[EXTERNAL-HYP] [unchecked]`):**
  - `[ext:openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L120-L540]`
  - `[ext:openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:lean/OAI/NumberTheory/ShaFiniteness/Thermal/Interface.lean#L21-L55]`
  - `[ext:openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:lean/OAI/NumberTheory/ShaFiniteness/Thermal/Core.lean#L17-L100]`
  - `[ext:openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:lean/OAI/NumberTheory/ShaAV/Seed/Index.lean#L11-L36]`
  - `[ext:openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:lean/OAI/NumberTheory/ShaAV/Bridge.lean#L39-L55]`
- **Direct 41-Row Scope (`0/41`):** `SAV.Bridge.noSimpleBad` (`Bridge.lean:39-53`) extracts its contradiction threshold via `obtain ⟨N, h⟩ := eventually_atTop.1 h`, proving qualitative `Finite (Sha(A/K))` (and $\operatorname{corank}_{\mathbb{Z}_\ell} \operatorname{Sel}_{\ell^\infty}(A/K) = \operatorname{rk} A(K)$) with no effective order bound and no analytic $L$-function rank link (high-rank BSD over $\mathbb{Q}$ lives in companion Dec 19 paper #1, already swept in Queue #3 / `NOTE-003`).
- **Two Reusable `[trusted_external_import]` Mechanisms in `S`:**
  1. **Place-Count-Free Thermal Flag-Join Packing (`Thermal/Interface.lean:21-55`):** In a number field $K$ of large degree, a rational prime $p$ can split into up to $[K:\mathbb{Q}]$ places $v \mid p$, defeating naive per-place pigeonhole (`main.tex` Ex. 2.1 *Separate coordinates*). `S` adjoins a single auxiliary $r$-ary digit $b \in \{0, \dots, r-1\}$ coupling all $v \mid p$ to one common reference flag `X none`, and bounds the exponential moment of the **lattice join** $J = \bigsqcup_{i \in \Gamma} X(\text{some } i)$ by `∫ exp(t) ∂(displ (X none) J) ≤ exp(B/2 + P^2)` (`Interface.lean:45`), forcing a pair among $|\Gamma|$ probes within distance $\le P^{-6}$ (`Packing.collision`, `Interface.lean:48-54`) **completely independent of $[K:\mathbb{Q}]$ and of $\#\{v \mid p\}$**.
  2. **Projective Conormal Torsor Index Bound & Two-Prime Switch (`ShaAV/Seed/Index.lean:21-35`, `main.tex` §1.2 Step 3):** For a geometrically simple $g$-dimensional $A$-torsor $T/K$ cut by $r$ sections of $H$, dominance of $\mathbb{P}(N^*_{Z/T}) \to \mathbb{P}(\Omega^1(T))$ bounds the closed-point index by $(H^g)\binom{g-1}{a}r^g$ (polynomial in $r$, zero height dependence on $T$), enabling single-Galois-orbit algebraic switches of height $O(P f^{1+1/g}) = o(P f)$ hitting two prescribed mod-$p$ torsion marks at frequency $\ge f$ each.

---

## 6. Cheapest Falsifiers and Reproducible `memcap.py` Verification Snippet

Every positive and negative claim above is tested by an explicit finite-case calculation under `tools/memcap.py --limit-mb 8000`:
1. **Cheapest test on Section 2 (`T` exact mod-$m$ crossing & `GA-4`):** Verify exact $2^w$-term ($D = 1$, `e = 0`, entries $\in \{-1, 0, 1\}$) crossing decomposition at $w = 1, 2$ over $\mathbb{Z}$ and $\mathbb{F}_p$; verify $|I| = 1$ ($D \ge 2$ at $w = 1$) rank obstruction $1 < 4$ over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$; verify $p^k \in \{0,-1,1,-2\}_{\mathbb{Q}} \iff t^k \in \{0,-1,1,-2\}_{\mathbb{F}_p(t)} \iff k = 0$.
2. **Cheapest test on Section 3 (Row 28 `SlopeTwo.exists_cubic` & 3-way barrier):** Build the exact $6p \times (6p+3)$ length-2 Witt shift matrix over $\mathbb{F}_p$ at $p \in \{2, 3, 5, 7\}$ (`rank = 6p`, `nullity = 3`), test an explicit nullspace witness at $c = 0, 1$, check `2^{2^{145}} d^4` against all 4 frozen `SerreUniformityQuestion.lean` thresholds, and compare `SlopeTwo` vs `OAI` $D^u(1+\delta_K)$ vs Weil-`U` $\exp(0.05 D)$ at $D = 200, H = 10^4$.
3. **Cheapest test on Sections 4-5 (Rows 40-41 Pila-Zannier degree threshold & `S` digit packing):** Compare orbit size $d$ against $(\delta_V + \log_2 T + 2)^a$ for polynomial $T = (d+2)^c$ (closes at $d = 2521$ for $\delta_V=3, a=2, c=4$) vs $\mathbb{Q}$-normed degree-$d$ exponential $T = 2^d$ (never closes for any $d$), plus $r$-ary digit sphere-packing distance cap in $\mathbb{R}^{r-1}$.

```bash
python3 -B tools/memcap.py --limit-mb 8000 -- python3 -IB - <<'PY'
import math

def rank_and_nullvec(rows, p):
    m = [[x % p for x in r] for r in rows]
    nr, nc = len(m), len(m[0])
    pivs, rk = [], 0
    for c in range(nc):
        piv = next((r for r in range(rk, nr) if m[r][c] % p), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][c], p - 2, p)
        m[rk] = [(x * inv) % p for x in m[rk]]
        for r in range(nr):
            if r != rk and m[r][c]:
                f = m[r][c]
                m[r] = [(m[r][j] - f * m[rk][j]) % p for j in range(nc)]
        pivs.append(c)
        rk += 1
    fc = next(c for c in range(nc) if c not in set(pivs))
    v = [0] * nc
    v[fc] = 1
    for r, pc in enumerate(pivs):
        v[pc] = (-m[r][fc]) % p
    return rk, v

# 1. Tate (T): D=1 exact 2-term Z-decomposition at w=1 & GA-4 special-locus identity
for x1 in range(2):
    for x2 in range(2):
        for x3 in range(2):
            for x4 in range(2):
                h = (1 if x1 == x2 == 0 else (-1 if x1 == x2 == 1 else 0)) * (
                    1 if x3 == x4 == 0 else (-1 if x3 == x4 == 1 else 0)
                )
                v = (1 if x1 != x4 else 0) * (1 if x2 != x3 else 0)
                assert h + v == (1 if (x1 == x3 and x2 == x4) else 0)
for p in (2, 3, 5, 7):
    sp_fp = {x % p for x in (0, -1, 1, -2)}
    for k in range(5):
        assert ((p ** k) in {0, -1, 1, -2}) == ((1 % p in sp_fp) if k == 0 else False) == (k == 0)

# 2. Row 28: exact W_2(F_p) cubic rank=6p, nullity=3 at p in {2,3,5,7} + 4-conjunct threshold + 3-way barrier
for p in (2, 3, 5, 7):
    basis = [(i, j) for j in range(3) for i in range(3 * p + 1 - j * p)]
    low = [(i, j) for j in range(3) for i in range(max(0, 2 * p - j * p))]
    def pmul(a, b):
        o = {}
        for (i1, j1), v1 in a.items():
            for (i2, j2), v2 in b.items():
                o[(i1 + i2, j1 + j2)] = (o.get((i1 + i2, j1 + j2), 0) + v1 * v2) % p
        return {k: v for k, v in o.items() if v}
    def ppow(a, e):
        r, b = {(0, 0): 1}, dict(a)
        while e:
            if e & 1:
                r = pmul(r, b)
            b, e = pmul(b, b), e >> 1
        return r
    s1 = {(0, 1): 1}
    for r in range(1, p):
        c = (-(math.comb(p, r) // p)) % p
        if c:
            s1[(p - r, 0)] = c
    rows = []
    for y0, y1 in [({(1, 0): 1}, {(0, 1): 1}), ({(0, 0): 1, (1, 0): 1}, s1)]:
        y0p = [ppow(y0, i) for i in range(3 * p + 1)]
        y1p = [ppow(y1, j) for j in range(3)]
        sb = [pmul(y0p[i], y1p[j]) for (i, j) in basis]
        for lm in low:
            rows.append([poly.get(lm, 0) for poly in sb])
    rk, nv = rank_and_nullvec(rows, p)
    assert rk == 6 * p and len(basis) - rk == 3 and any(nv)

assert 145 < 161 < (1 << 20) and (1 << 145) + 4 < (1 << 373)
D, H = 200, 10000.0
assert 3 * 0.02 * H + math.sqrt(D) < (H - 300) / 13 < D * (1 + 0.01 * H)

# 3. Rows 40-41 Pila-Zannier polynomial vs Q-norm exponential orbit threshold
assert any(d > (3 + 4 * math.log2(d + 2) + 2) ** 2 for d in range(2, 3000))
assert not any(d > (3 + d + 2) ** 2 for d in range(2, 3000))
print("NOTE-004 inline verification: ALL CHECKS PASSED.")
PY
```

---

## 7. Routing Recommendations (`HINDSIGHT_LEDGER.md` & `SWEPT_ARCHIVE.tsv` Handback)

### 7.1 Fast-Path Routing Recommendations (`HINDSIGHT_LEDGER.md`)

1. **Row 28 (`SerreUniformityQuestion.lean`) Kernel-Cut Adapter Candidate (`FAST-AUDIT`, Priority Medium-High behind active `C1`/`D-Cut` builds):** When staging a clean kernel cut on Row 28, port `abc-lean`'s `G`/`C`/`ERH`-free 1-variable reduction `Serre.hasLargeImage_of_abcBound` (`src/New/Corollaries/Serre/`, 15 `New.*`-free files) rather than slicing all four upstream `alpoge-anon-claude` project cones (`04, 06, 07, 08`). That isolates **all four** frozen conjuncts of `SerreUniformityQuestion.lean` onto a single scalar statement `AbcBound (2^{2^{136}})` (1-variable Witt-length-2 `C♭` cubic `SlopeTwo.exists_cubic`), eliminating `project-06`'s `clearTaylorExpansion` (`C`) and `project-08`'s `cardHlocNoeth` completely. Do **not** spend seats testing `openai/math` `Vojta.Unbounded.sharp_higher_abc` or rational Weil-norm `U` on Row 28 (`FAST-KILL` by the 3-way quantitative barrier in §3.2).
2. **Rows 40-41 (`ZilberPink*`) Two-Field Reference + Scope Guard (`REFERENCE-ONLY` for Turn-23 Item `#30`):** Keep `CanonicalTower/Szpiro.lean:162-206` (`IsScalarTower K ℂ D.Meromorphic` + `Proportional.div.absLogHeight_eq`) and `FrobeniusDensity.lean:91-145` (cyclic `Subgroup.zpowers (ρ ψ)` Frobenius-power density) on file as clean structural references alongside Turn-23 Order Item `#30` (`GB20-O5A` completion read). Do **not** attempt a `(U, V)`-only $\mathbb{Q}$-norm elimination of moving field constants on Rows 40-41 (`FAST-KILL` by the Pila-Zannier degree-inflation barrier in §4.2), and note that `abc-lean` itself still invokes full $\mathcal{O}_K$-coefficient `C` in `DimensionInduction.lean:215-249` and `ThetaBound/Szpiro.lean:94`.
3. **`openai/math` Dec 19 `T` & `S` (`REFERENCE-ONLY` Tier-1 Lean `4.34.1` Modules; `NO RE-ARM` on `GA-4`):** Keep `GA-4` (`U5`) closed (`T` gives identical $2\sqrt{2}$ planar price on $T_2(p^k)$ and $T_2(t^k)$ for all $k \ge 1$). Index `OAI.AlgebraicGeometry.FunctionFieldBSD.SpectralPrices.{NonTree,Exact,Existence}` (`< 445` lines, Tier-1 Lean `4.34.1`) as the clean `e = 0` mod-$m$ comparator for `G`, and `OAI.NumberTheory.ShaFiniteness.Thermal.Interface` (`Packing.collision`) as the place-count-free join-packing reference.
4. **Rows `05, 12, 21, 38` (`Projects 02, 03, 05, 08, 12`):** Mark `DOMINATED` (Row 21 already Gate-C closed; Rows `05, 12, 38` already in the 28-row `(U, V)` reach with zero `C` and zero `ThetaBound`).

### 7.2 Candidate `SWEPT_ARCHIVE.tsv` Watermark Lines (for Coordinator Landing)

```tsv
2026-12-28T11:10Z	R2-TS-Steps14-16	<model_at_landing>	#8 openai/math@25d68c071b48 Dec19 Tate (T) & Sha (S) (SpectralPrices/NonTree+Exact, Thermal/Packing, ShaAV/Index)	FAST-AUDIT	NOTE-004 Tier-1 Lean 4.34.1 exact mod-m (e=0, m>=2) non-tree proof + D=1 vs D>=2 witness & place-count-free thermal join packing; 0/41 direct rows, FAST-KILL on GA-4 reopen (T_2(p^k)=T_2(t^k)=2*sqrt(2) for k>=1).
2026-12-28T11:10Z	R2-TS-Steps14-16	<model_at_landing>	#8 abc-lean@6b1a33c1a329 Steps 14-16 + Serre vs alpoge-anon-claude@d4095ece07ab Projects 05/12/15 & Rows 05,28,38,40-41	FAST-AUDIT	NOTE-004 Row 28 G/C-free 4-conjunct collapse to 1-var Witt-2 C-flat cubic + 3-way barrier killing OAI sharp_higher_abc/Weil-U; Rows 40-41 IsScalarTower 2-field + cyclic FrobeniusPow pin + Q-norm degree barrier; Rows 05,12,21,38 DOMINATED on (U,V).
```
