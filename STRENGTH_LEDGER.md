# Gate C — Mathematical Strength & Anti-Renaming Ledger

Compact canonical register paired with Gate A (specification integrity) and Gate B (Lean kernel replay). Every Wave 17+ `P0` proposal and theorem must declare (i) its exact logical arrow (`<=`, `=>`, `<=>`, unconditional `ZFC =>`, or narrow class impossibility) against the anchors below, and (ii) in one sentence, its **Foundational Leverage** (which previously separate archive definitions, operations, or phenomena it explains through one independently defined structure).

> **Gate C Operating Rules (Converged Fable `1782802` + Carbon `90bb9c0` + Sol):**
> 1. **Zero gap-reduction credit for pure renamings (`<=>`):** Reformulating an anchor or benchmark scores `0` unless it changes problem class (finite/decidable/holdout-falsifiable) or proves an unconditional sub-theorem. `Unconditional (ZFC =>)` means no conjectural anchor is assumed—not established logical independence.
> 2. **Class impossibility & anti-dogmatism:** A no-go theorem earns credit only if the excluded class is defined independently of the target invariance and contains named natural candidates. **Scope rule:** every refutation in §3 is inherited strictly under its proved hypotheses; a materially different construction may reopen a route by explicitly naming which hypothesis of the obstruction it escapes.
> 3. **Analytic growth clause:** After `T-4^{++}` (`90bb9c0`), neither half-plane holomorphy, zero-freeness, nor finite order `< 1` suffices for Wall 3A; analytic gates require **quantitative vertical growth control sufficient for the proposed cancellation argument** (with polynomial growth `|L_{\pm\sigma}(\sigma+it)| <<_eps (1+|t|)^M` as the current standard certificate while sub-polynomial / order-0 thresholds are tested).

---

## 1. Six Canonical Anchors (Universal Archive Statements vs. Concrete Benchmarks)

| Universal Archive Anchor | Archive / Record Source | Concrete Benchmark Sub-Target |
|---|---|---|
| **`ANCHOR-ABC`** | `AbcInequalityRationals.lean` (explicit `tower 3 (12n+90)`) | **`ABC-QUAL-FREY`:** all-`eps` qualitative rational `abc` on semistable triples (`16 \| abc`); `#90` gives `SharpMordell => all-eps abc` with larger constant. |
| **`ANCHOR-AXD`** | Wave 1 `front2_fable.md` (`B20–B22`) | **`AXD-DYADIC`:** `(k-2) U_2 <<_eps N_k^{2+eps}` on `A = 2^k` (`B117`), restriction of full semistable `m_f <<_eps N^{2+eps}`. *(Note: bounding `v_2(m_f)` alone does not bound `m_f` without independent control of the odd part.)* |
| **`ANCHOR-ERH`** | `ExtendedRiemannHypothesis.lean` (universal) | **`ERH-F12-SIZE`:** zero-free strip `Re(s) > 1/2` / Weil positivity for `L(s, xi_1), L(s, xi_2)` on `F_{12}` (controlling `5A/5B` discrepancy `S_X` via `T-3`). |
| **`ANCHOR-ARTIN`** | `ArtinHolomorphy.lean` (universal) | **`ARTIN-A5-PAIR`:** entirety of even icosahedral `L(s, chi_3), L(s, chi_3')` (pair holomorphy `|ord Q| <= ord P`). |
| **`ANCHOR-DED`** | `DedekindConjecture.lean` (universal) | **`DED-A5-RHO4`:** entirety of `L(s, rho_4) = zeta_{K_h}/zeta` (settling the remaining `240/3,481` join–meet pairs after `9a206ef`/`e9289e1`). |
| **`ANCHOR-GEOM`** | `HeightConjecture.lean`, `LangSilvermanConjecture.lean`, `ZilberPinkConjecture.lean`, `ZilberPinkHeights.lean` | **`GEOM-INTERFACE`:** literal vertical log-wedge lattice (`InLogLattice`) & `TopFormModel` vs pure/mixed period-domain predicates (`ZilberPink*`). *(Note: no `AbsoluteShtukas.lean` exists in the 41 unmodified archive files, verified `astra_w17_higherdim`.)* |

---

## 2. Active Open Proof Obligations & Known Logical Arrows

| Obligation | Pillar | Logical Relation to Anchors / Benchmarks | Status & Exact Remaining Crux |
|---|---|---|---|
| **`OBL-Z1-LATTICE`** | `Z1/Z3` | **Unconditional** fixed-field local theorems | Every rational prime is classified. The 26 dyadic additive classes have one-prime pointed rings. The exact quartic is Gate-B certified in #94. General finite generation for other derivations requires a model that handles colliding zeros. [All primes](wiki/pages/10-verified-building-blocks.md#b390-the-elliptic-logarithmic-slope-at-every-rational-prime) · [Dyadic models](wiki/pages/10-verified-building-blocks.md#b391-quadratic-keys-and-a-single-vertical-prime) · [Integral obstruction](wiki/pages/10-verified-building-blocks.md#b377-horizontal-coefficients-and-colliding-zeros-of-a-derivation) |
| **`OBL-Z3-BRIDGE`** | `Z1/Z3` | **Unconditional** forward transfers on Pairs 2, 6, 7 and 5. An independent global height estimate would imply the qualitative Frey benchmark. | The genus-two collision kills single-section vanishing without an integral-fibre hypothesis. Native Pair 1's intercept and the global upper bound on configuration-space heights remain open. [Marked collision](wiki/pages/10-verified-building-blocks.md#b387-the-marked-collision-test-and-five-dyadic-types) · [Diagonal budget and receiver](wiki/pages/10-verified-building-blocks.md#b394-diagonal-poles-and-the-finite-maximum-spanning-tree) |
| **`OBL-Z5-AXD`** | `Z5` | The sharp semistable degree bound is **qualitatively equivalent** to rational abc on the stated Frey domain. | Blind Z5 identifies the old and new factors on ten squarefree examples, the individual newform partners and the optimal symmetric-square period formula. Uniform joint growth of the odd and dyadic factors and the archive's prescribed intercept remain open. [Pairing](wiki/pages/10-verified-building-blocks.md#b379-old-level-and-newspace-factors-of-the-frey-congruence-index) · [Degree, congruences and area](wiki/pages/10-verified-building-blocks.md#b389-squarefree-frey-congruences-and-the-symmetric-square-period) |
| **`OBL-Z5-H2`** | `Z5` | **Unconditional (`ZFC =>`)** function-field theorem & no-go | Trace-different proof (`02e4a64`) derives `D_log = R + S - f^*(0+1+infty)` without `d/dt` (failing over `Z` where evaluation kills `c lambda - a`), using `k(lambda)`; characteristic-blind `(F_p[t], Q[t], Z)` no-go remains in `W17-6P3`. |
| **`OBL-Z2-HOLO`** | `Z2` | The even Maass lift would imply pair holomorphy and the quintic Dedekind benchmark. | At 41959 the binary determinant-one minimum is $P^2$, with $W=-1$ under quadratic twist. The scalar minimum is $P$. The 7+2 cone and real $(0,1)$ holomorphy of $L_4$ are established. Complex denominator cancellation remains open. [Blind Z2](wiki/pages/10-verified-building-blocks.md#b392-binary-lifts-at-41959-and-the-tensor-cone) |
| **`OBL-Z2-SIZE`** | `Z2` | The growth-controlled Wall 3A gate follows from the zero-free size benchmark. | Under the two cyclic Hecke GRHs the H3 triangle gives $42.2680106966\ldots$. Every certificate in the tested single-moment class exceeds $10.70$, above half-spacing $2/\sqrt5$. The genuine signed residual is open. [Scope of the obstruction](wiki/pages/10-verified-building-blocks.md#b393-the-h3-single-moment-obstruction) |
| **`OBL-GEOM`** | `Geom` | **Unconditional** local comparisons for invariant volume and curve differentials | The top log/Kähler quotient at a vertical DVR has length at most one. Elliptic stabilization is sharp at six. Potentially good abelian varieties eventually have zero total defect, including both genus-two Jacobians from four. Individual curve differentials can retain positive floors. [Top wedge](wiki/pages/10-verified-building-blocks.md#b380-the-value-group-and-the-top-logarithmic-wedge) · [Sharp bound](wiki/pages/10-verified-building-blocks.md#b381-the-sharp-universal-elliptic-stabilization-dimension) · [Jacobians](wiki/pages/10-verified-building-blocks.md#b399-eventual-zero-defect-for-potentially-good-abelian-varieties) · [Fermat quartic](wiki/pages/10-verified-building-blocks.md#b400-residual-curve-floors-and-the-fermat-quartic) |

---

## 3. Anti-Forgetting Register — Proved Refutations & Exact Scopes

Do **not** re-propose closed routes without explicitly naming which proved hypothesis below your construction escapes:

| Killed Route / Claim | Exact Proved Refutation & Hypothesis Scope | Primary Commits |
|---|---|---|
| **Arbitrary rank-1 `Z5` carrier `(L_P, A_S, phi_P)`** | Normal form `phi_P = 1/rad(abc)` trivially satisfies every sheaf clause (`B20–B22`); the independent archimedean bound is `abc` verbatim. | Wave 1 `front2_fable.md`, `1782802` |
| **Algebraic/rational Wronskian `phi_P = r(a,b)`** | **Lemma R** (`1782802`, qualified `90bb9c0`): `rad(abc) r(a,b) in Z` on coprime pairs off a closed set `=> r in Q[x,y]` (`|r| >= 1/M` off `{r=0}`); algebraic upgrade via HIT. Does not exclude non-rational arithmetic carriers. | `29ce3c3`, `1782802`, `90bb9c0` |
| **Unrestricted Conductor Blindness of `Forms`** | **Refuted:** exact cubic `B_3^{3/2} e^{h_3} = |abc|` (`6efb332`, confirmed `1782802`); `(h_Disc, h_3)` recovers `{a,b}`. Survives strictly as bounded-oscillation / fixed-finite-`S` truncation blindness. | `6efb332`, `29ce3c3`, `1782802` |
| **5 Unenriched Foundational Geometries vs `Z1–Z5`** | `0/5` pass Gate 1 as tested (Buium archimedean cost, Breuil–Kisin `p=2` lift residues `(0,1,1)`/`(1,0,0)` on `SI-10`, liquid Convex-Shadow Lemma, Connes–Consani/IUT). Does not exclude materially enriched hybrids escaping those hypotheses. | `29ce3c3`, `5dfa7e0` |
| **`Phi = Q_8` causes `+1/8` dyadic excess** | **Refuted (triple-family):** `x^3-2x` (`(1,3,7)/(1,2,3)`, `Sw=6`, `5/4`) and `x^3+x` (`(1,5)/(1,2)`, `Sw=4`, `5/6`) both have `Phi = Q_8` with `0` excess. | `1782802`, `90bb9c0`, `W16-6P5` |
| **`Rival 3'`: numerical `Z1` invariants `->` `v_2(m_f)`** | **Killed in both Frey regimes** (`90bb9c0`, `02e4a64`): semistable Frey (`16 \| abc`) has `alpha_2 = 0` identically (matched `N = 171798` curves have `v_2(m_f) = 13` vs `14`); all 5 wild-additive cells also split. *Scope:* refutes numerical local predictors; full graded section algebra can still recover `E` via `Proj` (`02e4a64` §4.3). | `90bb9c0`, `02e4a64` |
| **Finite-order vertical growth suffices for Wall 3A** | **Refuted (`T-4^{++}`):** `F(W) = kappa W^beta cos(W^theta)` (`0 < theta < 1-beta`) yields holomorphic, zero-free `L_{\pm\sigma}` on `Re(s) > 1/2` of finite order `< 1` (`11/14`), yet `B_X = Omega(X^{2beta})`. *(Subject to `Astra Lane 1` check of Chebotarev-error growth order.)* | `90bb9c0` (upgrading `9a206ef`/`e9289e1`/`1782802`) |
| **Unrestricted `F_p[t]` derivation-free `H2`** | **Pure-ring cheat:** `R^p = F_p[t^p]` is definable in `(R, +, .)`; `R^p`-basis differentiation `D_u` reconstructs `d/dt` up to `F_p^x`. Requires characteristic-blind `(F_p[t], Q[t], Z)` compilation (`k(lambda)` trace-different proof `02e4a64` sits outside that gate). | `90bb9c0`, `02e4a64` |
| **Wild excess confined to `(III, 6)` or filtered inertia** | **Cross-family certified (`W16-6P5` + `b187548` + Carbon audit; plus `02e4a64`):** `(II, 6)` `x^3+2x+2 = 7/8` (`+1/24`), 2-isogeny `x^3-x -> x^3+4x` (`3/8 != 1/4`), and 2-isogeny `E_{1,3} -> E_{8,1}` (`N=24`, `3/4 -> 1`, `(III*, 10, 3, 1)` `+1/12`). | `02e4a64`, `b187548`, Carbon `W16-6P5` audit |
| **Product-factor additivity of `dlog`-cone in `dim >= 2`** | **Refuted (narrow class):** mixed witnesses strictly drop `alpha_2(E_1 x E_1)` from `7/4` to `5/4` (`m=2` jump) and `alpha_2(E_1 x E_0)` from `17/8` to `27/16` (`m=4` jump); fixed base-field `Q_2` only. | Astra `higherdim` |

---

## 4. Holdout Registry (`H1` Sealed · `H2` Anti-Cheat · `H3` Calibration)

| Holdout | Status | Target & Integrity Rule |
|---|---|---|
| **`H1` (Z1 blind holdout)** | **Sealed and unscored** | Frozen solver SHA-256 `bf1a7c18d6a9492e5eb099c76c445a8b415f655f606926f8e5b063554d71510e`. [Solver receipt](wiki/pages/10-verified-building-blocks.md#b391-quadratic-keys-and-a-single-vertical-prime) |
| **`H2` (`Z5` Wild Function-Field)** | **ACTIVE (ANTI-CHEAT LOCKED)** | Sealed draws `(a, b, c) = (t^p g, 1, t^p g + 1)` and `b != 1` / hidden wild primes `pi(t) != t` under simultaneous `(F_p[t], Q[t], Z)` compilation with `R^p`/Cartier/`Omega^1`/`k(lambda)` banned. |
| **`H3` (Z2 smoothed calibration)** | **Open for the genuine signed window** | Under the two Hecke GRHs the universal single-Poisson-moment budget cannot resolve half-spacing. The window needs additional information on the signed zeros. [Coefficients and obstruction](wiki/pages/10-verified-building-blocks.md#b393-the-h3-single-moment-obstruction) |

## Strength of the v20 archive comparisons

[derived] Assuming the genus-two BMY statement yields an all-prime rational abc slope $5/3+\eta$ with a computable intercept. The relative lattice has zero slope at a multiplicative $I_m$, while the `IsDualising` cokernel has length $m$ and contributes $m\log Np$ to `nodeSum`. The archive's all-exponent abc statement remains open. Meanwhile `ThreeSets` implies `ManyTerms` at zero additional tower levels. Exponent eight in `FourTermEquation` has an actual fixed-field counterexample. [BMY](wiki/pages/10-verified-building-blocks.md#b395-node-thickness-and-the-conditional-rational-abc-slope) · [Four terms](wiki/pages/10-verified-building-blocks.md#b396-why-fourtermequation-excludes-exponent-eight) · [Twelve graph rules](wiki/pages/10-verified-building-blocks.md#b397-the-twelve-implication-rules-and-the-many-term-tower)

[derived] Products and finite covers retain the three-point cusp loss. Diagonal poles on $M_{0,d+3}$ reduce the complex stable mass to one logarithm and impose the finite maximum-spanning-tree budget. A receiver of the required dimension and a global upper bound in truncated primes remain open. [SI-10](wiki/pages/10-verified-building-blocks.md#b382-products-and-ramified-covers-retain-the-cusp-loss) · [Escape Route 2](wiki/pages/10-verified-building-blocks.md#b394-diagonal-poles-and-the-finite-maximum-spanning-tree)

[computed] Pass v20 certifies 94/94 tracked Lean 4.34.1 modules through Audit #31, with the four newest each passing 22/22 mechanical conditions and receiving PASS + QUALIFY. W17-6P1's release headline gives 21 VERIFIED, 9 QUALIFIED and 0 REFUTED. B386 preserves the literal row labels. The four W12 embedded reductions enter as audit evidence. [v20 formal inventory](wiki/pages/08-lean-inventory.md#lean-register-at-pass-v20) · [W17-6P1](wiki/pages/10-verified-building-blocks.md#b386-w17-6p1-on-bolza-and-the-nodal-curve-at-277) · [W12-P16](wiki/pages/10-verified-building-blocks.md#b385-four-compiled-reductions-and-twelve-geometric-leaves)
