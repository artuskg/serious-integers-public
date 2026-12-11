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
| **`OBL-Z1-LATTICE`** | `Z1/Z3` | **Unconditional (`ZFC =>`)** | Full graded logarithmic pluriform lattice `L_m(E, O, 2)` (`6efb332`, `b187548`), **finite-model existence theorem** (`R_log = oplus H^0(C, O_C(m D_log))` for logarithmic derivation ideals `J_v(D)`), and uniform wild dyadic law prior to unsealing `H1`. *(Quartic `alpha_{Q_2(2^{1/4})}(E_0, omega_0) = 7/8` settled at `b187548`!)* |
| **`OBL-Z3-BRIDGE`** | `Z1/Z3` | **Unconditional (`ZFC =>`)** for forward finite/scheme transfers (`b187548`: Pairs `2, 6, 7` + `5`); global height bound `=> ABC-QUAL-FREY` on `(0, 3)` | Lift `[2g, 2g+1]` normalization + Riemann–Roch to `g >= 2` (marked-section collision test), test `dim = 2` (`E_1 x E_1`), and settle Pair 1's native `[F:Q]` intercept (`b187548` List A #1). |
| **`OBL-Z5-AXD`** | `Z5` | Full `m_f` bound **`<=> ANCHOR-AXD <=> ABC-QUAL-FREY`** (`16 \| abc`); Eisenstein/Tamagawa split is **Unconditional (`ZFC =>`)** | **Coefficient-prime `l = 2`** decomposition of `v_2(m_f)` on Frey curves (`N = 30..510`, `A = 2^k`): separate Eisenstein/component-group visibility (`O(log rad)`) from irreducible cuspidal-cuspidal 2-adic congruences, plus independent control of the odd part of `m_f`. |
| **`OBL-Z5-H2`** | `Z5` | **Unconditional (`ZFC =>`)** function-field theorem & no-go | Trace-different proof (`02e4a64`) derives `D_log = R + S - f^*(0+1+infty)` without `d/dt` (failing over `Z` where evaluation kills `c lambda - a`), using `k(lambda)`; characteristic-blind `(F_p[t], Q[t], Z)` no-go remains in `W17-6P3`. |
| **`OBL-Z2-HOLO`** | `Z2` | Pair holomorphy **`<=> ARTIN-A5-PAIR`**; even `GL_2` Maass lift **`=> ARTIN-A5-PAIR` + `DED-A5-RHO4`** | Local `p = 41959` Euler-factor check and `F_{10}/F_6` root-number analysis for `rho_4 = Ind_{S_3} sgn - Ind_{D_5} sgn` (`W17-6P2` in flight; `W16-6P5` under Carbon audit). |
| **`OBL-Z2-SIZE`** | `Z2` | Full 3A Gate (with sufficient vertical growth control) **`<= ERH-F12-SIZE`** (equiv. via Weil separation) | Test exact sharp threshold between `T-4^{++}` finite order `< 1` and sub-polynomial `log |L| << (1+|t|)^eta` / polynomial growth (`W17-6P2`, `Astra Lane 1`), and compute exact smoothed Weil remainder `R_GRH(X; N_Q)` on `F_{12}` for `H3`. |
| **`OBL-GEOM`** | `Geom` | Connects to **`ANCHOR-GEOM`** | Dim-2 mixed log-wedge sub-additivity (`E_1 x E_1 = 5/4 < 7/4`, `E_1 x E_0 = 27/16 < 17/8`): test asymptotic `alpha_2(E_1^d)/d` as `d -> infty` and connect `InLogLattice` / `TopFormModel` to finite-model section rings `R_log`. |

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
| **`H1` (`Z1` Blind Holdout)** | **100% SEALED (DO NOT COMPUTE)** | `y^2 = x^3 + x + 3` (`(III, 4, 3, 1)`) and `y^2 = x^3 + 2x + 4` (`(III, 8, 7, 5)`), both `Phi = SL_2(F_3)`. Ground truth stays uncomputed until candidate geometric `Z1` laws (e.g. `W17-6P1`'s closed-form algorithm) pre-register blind predictions. |
| **`H2` (`Z5` Wild Function-Field)** | **ACTIVE (ANTI-CHEAT LOCKED)** | Sealed draws `(a, b, c) = (t^p g, 1, t^p g + 1)` and `b != 1` / hidden wild primes `pi(t) != t` under simultaneous `(F_p[t], Q[t], Z)` compilation with `R^p`/Cartier/`Omega^1`/`k(lambda)` banned. |
| **`H3` (`Z2` Smoothed Calibration)** | **CALIBRATION ONLY** | Oriented `S_X / sqrt(X)` on `2*10^4 < X <= 10^7`: asymptotic `mu in (4/sqrt(5)) Z` under `ERH-F12-SIZE` (`W_1=W_2=+1`), NOT a finite-`X` GRH falsifier unless proven smoothed Weil remainder `R_GRH(X; N_Q) < 2/sqrt(5) ~= 0.8944`. |
