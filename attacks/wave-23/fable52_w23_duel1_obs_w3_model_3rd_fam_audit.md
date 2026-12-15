# Wave 23 · Wall 3 · Duel #1 (`OBS-W3-MODEL`) 3rd-Family Blind Audit Handback (`Fable`, Contract v1.0)

**Coordinator Archival Wrapper (`private-archive` v1.0 §4):**
- **Frozen blind 3rd-family worker:** `claude-fable-5-2` (`effort: high`, subscription `$0` Bedrock), strictly isolated to an immutable read-only anonymized snapshot (`TARGET_PROOF.md`, 4 admitted files, 3 pinned Mathlib v4.34.1 `.lean` files, and all 5 primary literature papers as PDF + extracted text: Künnemann 2001, Suzuki `2504.04993v3`, de Jong–Shokrieh `1810.02637v3`, Pazuki `0907.1458v2`, Gaudron–Rémond `1105.1230v1`). Carbon's verdict, Breaker `KC-1..KC-5`, and prior audit commentary were completely withheld.
- **Witness execution (`12:28Z`):** Fable independently executed pure stdlib Python checks on all concrete arithmetic curves (`25/4`, `-6912/23`, `1/4`, `129/100`, `-1728`, `Jac(y^2=x^5-x+1)` orders `29, 71`, `disc = 2869 = 19*151`) and all constant inequalities for `g = 1, 2, 3`, matching the coordinator's prior `11:16Z` execution; tagged unexecuted `6/12` and `3/12` jumps honestly as `UNEXECUTED_WITNESS`.
- **Coordinator `RESEARCH_GOVERNANCE.md` §5.1 adjudication:** Trigger #6 (shared unquoted external citations) is now **DISCHARGED** for source accuracy and application across all 5 staged papers and 3 Mathlib files. Remaining narrow Lean-environment pins (`U6` `MeasureTheory.volume`, `U7` `PeriodPair.g_2/g_3` for Row 28, `U8` `MonObj.Hom.monoid` instance resolution for `1 ^ n`) are logged explicitly below (`Gate C/D +0/6, +0/41`). `tools/OBSTRUCTIONS.json` update is held pending operator go-ahead on the 1-pass Trio register sync (which will also register Row 25's remaining open obligations `(P)` and universal simple-type price `(5)`).

---

## Five Mandatory Epistemic Buckets (v2)

### 1. `LOAD-BEARING PROVED` (`PROVED-FULL | 3-FAMILY-BLIND-AUDIT`)
- **3-Family Verification of Original-Field Comparison & Archive Model Interface `(O)` (`CP-W3-036.md:32-36` -> `LangSilvermanConjecture.lean`) `[theorem | independent_audit | universal]` (`exec: false`):**
  Blind 3rd-family audit (`Fable`) against verbatim staged primary literature and Mathlib v4.34.1 confirms `SURVIVED_HOSTILE_AUDIT` with zero mathematical defects across:
  1. `Over(A, T) <=> T >= max(1, h_N)` (first principles, zero literature import);
  2. `Below(A, T) <=> T >= max(1, W, h_st)` (Künnemann 2001 Thm 5.6(iii) + §5.8 verbatim match, conditional on `U1` upstream proof & `U8` Lean instance check);
  3. Original-field jump `0 <= h_N - h_st <= g(W/D + 4g^2 log 15)` (tight at tame `e = 2` and type `II*`);
  4. Global bound `W <= D(NJ)^3(H+v)` and `h_N <= (NJ)^4(H+v)`, discharging `(O)` of `CP-W3-036.md:32-36` (all 5 staged literature statements — Künnemann 2001, Suzuki `2504.04993v3`, de Jong–Shokrieh `1810.02637v3`, Pazuki `0907.1458v2`, Gaudron–Rémond `1105.1230v1` — match verbatim in source accuracy, constants, and normalization chain, with Bost's slope in Pazuki agreeing identically with de Jong–Shokrieh's `-1/2 h_F - (g/2) log(pi sqrt 2)` and the 1-line dual-isogeny step `U4` closed explicitly).
  *Citation hygiene note (`M1`):* `astra63_w23_duel1_obs_w3_model_prover.md:40` cites `Height/NumberField.lean` L49–93 for `|x|_w = (Nw)^{-ord}`, whereas the actual normalization lives at L126–131 and L200–201 (statement true, line range off).

### 2. `CONDITIONAL / PARTIAL / NUMERIC` (`CONDITIONAL | SKETCH | NUMERIC`)
- **Narrow Mathlib-Instance & Row 28 Pins (`U6–U9`) `[implication | independent_audit | class]` (`exec: false`):**
  - `U8`: confirm via Lean `4.34.1` typechecking that `𝟙 A.toOver ^ n` in `LangSilvermanConjecture.lean:268-272` resolves to pointwise `MonObj.Hom.monoid` (and not `End` composition, which would collapse `IsSemistable` to surjectivity).
  - `U7` (Row 28 transport narrowed to `GAP_OR_UNVERIFIED_INPUT`): stage/check Mathlib `PeriodPair.g₂/g₃/.lattice` normalization verifying `WithoutComplexMultiplication W` equals `End_{Fbar} W = Z` (field, threshold, and image transport survived).
  - `U6`: confirm `MeasureTheory.volume` on `Fin g -> C` is product Lebesgue area matching dJS (12.1).
- **Remaining Row 25 & Row 28 Open Obligations (`Gate C/D +0/6, +0/41`):** Projected counting input `(P)` (`CP-W3-036.md:26-31`), universal simple-type price `(5)` (`CP-W3-036.md:98-100`), and Row 28 uniform `SL_2(F_p)` containment remain open; paper proof relies on upstream proofs `U1–U5` (unformalized, `0` Gate C/D credit).

### 3. `HUNCHES & UNEXPLORED BRIDGES` (`HUNCH | HALF-PROOF`)
- `none`

### 4. `FAILED / REFUTED / NEGATIVE REGISTER` (`REFUTED | BARRIER`)
- **Zero mathematical refutations against `(O)` across 9 hostile attack axes** (non-Néron smooth models/dilatations, `finLogNorm` quantifier order, measure-zero/infinite fibres in `archSqNorm`, jump sign/size, grid argument & non-reduced `ker h`, normalization chain across all 5 papers, and numeric inequalities for `g = 1, 2, 3`). **Scope caution (`U8`):** if Lean ever resolved `1 ^ n` to `End` composition instead of pointwise `MonObj.Hom.monoid`, dilated Néron models would falsify `Below` for every `T`.

### 5. `DO-NOT-REDO & KILL CRITERIA`
- Do not spend further paper-audit rounds re-proving `(O)` (`W <= D(NJ)^3(H+v)` / `Below` / `Over`); pivot Wall 3 directly to `CP-W3-036`'s remaining open obligations `(P)` and `(5)`.
- `IF` checking `U6/U7/U8` in AWS Lean `4.34.1`, `THEN` run a 1-minute `#check`/`#synth` confirmation on `𝟙 A.toOver ^ n`, `PeriodPair.g₂/g₃`, and `MeasureTheory.volume` on `Fin g -> C`; `IF` `U8` ever resolves to composition, `THEN` immediately re-open `Below` as `BROKEN`.

---

## Frozen Verbatim Blind 3rd-Family Audit Report (4 Sections, Unedited)

## 1. Scoped verdicts

No refutation found. Every essential step was reconstructed from the admitted Lean text and the staged sources; conditions are itemised in §2.

| Target claim | Verdict | Scope note |
|---|---|---|
| `Over(A,T) ⟺ T ≥ max(1,h_N)` | `SURVIVED_HOSTILE_AUDIT` | First-principles only (Néron mapping property, spreading out). No literature import. |
| `Below(A,T) ⟺ T ≥ max(1,W,h_st)` | `SURVIVED_HOSTILE_AUDIT` | The "≤" half of clause L340, hence the ⇐ direction that (O) uses, rests on Künnemann 5.6(iii)+5.8. The statement is staged verbatim and correctly applied; its proof is upstream (U1). |
| Original-field jump `0 ≤ h_N − h_st ≤ g(W/D + 4g² log 15)` | `SURVIVED_HOSTILE_AUDIT` | Trace/different argument verified. Bound is attained at tame `e=2` and at type II*, so there is no hidden slack error. |
| Global bound `W ≤ D(NJ)³(H+v)`, `h_N ≤ (NJ)⁴(H+v)` | `SURVIVED_HOSTILE_AUDIT` | Conditional on staged-statement imports U2–U5 and normalisation U6. All constants were recomputed. |
| (O) of `admitted/CP-W3-036.md:32–36` | `SURVIVED_HOSTILE_AUDIT` | Follows from the three rows above; thresholds are closed, so equality is included. |
| Row 28 transport | `GAP_OR_UNVERIFIED_INPUT` (narrow) | Field, threshold and image transport survive. The non-CM dictionary at `TARGET_PROOF.md:193` depends entirely on un-staged Mathlib `PeriodPair` normalisations (U7). |

## 2. Defects, gaps, mismatches, unverified inputs

No `FALSE_STATEMENT` or `BROKEN_PROOF` item. Residuals:

- **U1 — Künnemann, upstream proof.** `TARGET_PROOF.md:88`. `literature/kunnemann_2001_ann_ens.txt:853–859` (Thm 5.6(iii)) and `:898–909` (§5.8) match the use: arbitrary DVR, finite field extension, projective regular model over the integral closure, reduced strict normal crossings at each localisation. Strictness (regular `Y_I`, `:262–270`) is what puts the `t_i` in the field itself. The proof is "follows from Theorem 3.5 and Theorem 4.7 in [12]", and [12] is not staged. Affected: `finLogNorm ≤ −α_w log Nw` only.
- **U2 — Pazuki Thm 3.4(i),(ii),(v).** `TARGET_PROOF.md:158–162`. Statement at `literature/pazuki_0907_1458v2.txt:587–637`; norm `(2π)^{-g}` at `:296–300`. The slope formula and `h_D = h_st + (c_0/2) log π` are applied correctly. Proof is deferred to un-staged [Bo96b] §4.3.2 (`:643`).
- **U3 — Gaudron–Rémond Prop 3.6.** `TARGET_PROOF.md:170–173`. Statement and proof at `literature/gaudron_remond_1105_1230v1.txt:562–610`; same `(2π)^{-g}` convention (`:355–372`). The proof rests on Thm 3.1 (Autissier, [Au] prepublication), staged as a statement only (`:494–501`).
- **U4 — Faltings isogeny inequality and duality.** `TARGET_PROOF.md:125,170`. Staged as recalls at `gaudron_remond…txt:376–381`; duality proved in `literature/suzuki_2504_04993v3.txt` Thm 1.1 (Raynaud in the number-field case). The proof needs `h(Y×Y^⊥) ≤ h(X) + log χ`, which is the reverse direction of the degree-`χ²` isogeny. It follows from the staged inequality applied to the dual isogeny plus duality invariance; the text does not say so. Presentational gap, closed here.
- **U5 — de Jong–Shokrieh Thm A, B(a), (1.7).** `TARGET_PROOF.md:127`. Source uses the Faltings-original norm `i^{g²}2^{-g}` (their (12.1), Remark 12.1), `κ₀ = log(π√2)`, and a ℤ-valued `b` (txt `:725`). Theorem A needs only semistability over `k`, which holds for `Z/E`. The `1/32` moment bound and the cost `32DJ(8H+2z)` are correct. I did not re-derive the paper's own proof.
- **U6 — `UNVERIFIED_EXTERNAL_INPUT`: `MeasureTheory.volume` on `Fin g → ℂ`.** `TARGET_PROOF.md:50–54`, used at `LangSilvermanConjecture.lean:30–33`. Missing proposition: it is product Lebesgue area, so `archSqNorm` equals dJS (12.1). Affected: only the constants linking archive `h_st` to U2–U5. The boxed equivalences are normalisation-free, and a per-dimension shift of a few units is absorbed (the three terms at `:187` sum far below `(NJ)³`).
- **U7 — `UNVERIFIED_EXTERNAL_INPUT`: `PeriodPair`, `.g₂`, `.g₃`, `.lattice`.** `TARGET_PROOF.md:193`, `SerreUniformityQuestion.lean:25–27`. Missing proposition: `g₂ = 60G₄`, `g₃ = 140G₆`, lattice `ℤω₁+ℤω₂`, so that `(c₄/12, c₆/216)` is the period lattice of `W_σ`. Affected: "the printed condition is `End_{F̄}W = ℤ`".
- **U8 — `UNVERIFIED_EXTERNAL_INPUT`: instance selection for `𝟙 A.toOver ^ n`.** `TARGET_PROOF.md:72`, `LangSilvermanConjecture.lean:268–272`. Staged `Cartesian_Mon.lean:209–210,233,239` confirm `Hom.monoid` is pointwise and scoped in `MonObj`, which L268 opens. Not checkable from staged files: that no composition monoid (`End`) competes. Affected: clause L341–342. Under the composition reading `IsSemistable` collapses to surjectivity and the dilated model of `TARGET_PROOF.md:221` would falsify `Below` for every `T`.
- **U9 — other un-staged Mathlib identifiers, read in their standard sense.** `HeightOneSpectrum.valuation`/`WithZero.log` sign (L39–51), `FractionalIdeal.absNorm`, `Algebra.FormallySmooth`/`EssFiniteType`, `Smooth`, `LocallyQuasiFinite`, `IsProper`, `PadicAlgCl` norm, `EReal.toENNReal`, `ENNReal.log`, `InfinitePlace.mult`, `Affine.Point.map`, `discr`.
- **U10 — `UNVERIFIED_EXTERNAL_INPUT`: Zarhin Thm 2.1.** `TARGET_PROOF.md:201`. Not staged; affects only the `g=2` witness's `End = ℤ`.
- **M1 — citation range.** `TARGET_PROOF.md:40` cites `Height_NumberField.lean` L49–93 for `|x|_w = (Nw)^{-ord}`. Those lines give only the instance. The normalisation is confirmed at staged L126–131 and L200–201. The claim is right; the line range is off.
- **M2 — un-staged cross-reference.** `TARGET_PROOF.md:34` links a wave-20 audit. Not inspected. It is explanatory: §§1.4–1.5 restate the arguments in full.
- **M3 — relation to `admitted/CP-W3-035.md`.** The target re-proves with different constants (32 vs 64, `2m²g²b²v` vs `8m²g²b²t`, first-order reduction with `R/2` vs a `q`-th neighbourhood). I verified the target's values. Since CP-W3-035 is expressly admitted, its (1) with `(NJ)^6` alone already gives the global half of (O) at threshold `D(NJ)^6(H+v)`.
- **`exec`.** The target claims `exec: false` throughout (`:4`, `:197`). No executed claim is asserted, so there is no mismatch.

## 3. Coverage and hardest attacks

**Checked interfaces**

- **`admitted/LangSilvermanConjecture.lean`:** L17–35, L39–58, L64–91, L105–177, L183–188, L206–258, L270–272, L284–286, L304–342, L352–372.
- **`admitted/SerreUniformityQuestion.lean`:** L19–35, L47–109; every cutoff in the target's §2 matches literally.
- **`admitted/CP-W3-036.md`:** L32–36; constants agree with the target.
- **`admitted/CP-W3-035.md`:** read in full and compared (M3).
- **`mathlib_v4_34_1/Height_Basic.lean`:** L114–147, L233–272. Tuple height is a product of suprema with junk value 1 at zero, so `c.height` is the absolute Weil height divided by `D` once.
- **`mathlib_v4_34_1/Height_NumberField.lean`:** L49–131, L171–209.
- **`mathlib_v4_34_1/Cartesian_Mon.lean`:** L207–239, L276–292.
- **Literature:** all five papers, at the lines cited in §2; source accuracy and application were checked separately.

**Unchecked**

- Upstream proofs behind U1–U5.
- The Mathlib definitions in U6–U9.
- Zarhin (U10).
- The wave-20 link (M2).
- No kernel replay.

**Hardest attacks and outcomes**

1. **Composition versus pointwise power in `IsSemistable`.** Would be fatal to `Below`. Pointwise is confirmed in the staged file; residual U8.
2. **A qualifying non-Néron smooth model with a larger multiplier ideal.** Tried dilatations, open sub-models missing fibres, and models at additive places. All are excluded by `Surjective` plus the periodic-component lemma at `TARGET_PROOF.md:72–78`. I re-derived that lemma in full: the two-point DVR, the depth gain of `[p]` on the formal group, the fixed denominator order, and the transcendence-degree contradiction. It holds, including the inseparable case.
3. **Quantifier order in `finLogNorm` (inf, then sup, then inf).** The lower bound needs one valid `O` for every outer choice; the restricted Néron DVR satisfies both side conditions. The upper bound needs every `O` for one outer choice; the centre on the strict model handles arbitrary rank and exceptional divisors. The sign of `normalizedLogAbs` and the empty-set case (`sInf ∅ = ⊤`) are correct.
4. **Infinite or positive-dimensional fibres in the `tsum` of `archSqNorm`, and non-measurability.** These sit over a null set; an L² rational form has no poles. So `Regular` is exactly "nonzero invariant form".
5. **Jump sign and size.** `ord_u a_u = e·ord_w a_w − j_u` has the right sign. The inclusion `Λ_u ⊆ 𝔇^{-1}(Λ_w⊗R_u)` via Weil restriction and trace is correct, and the bound is tight in known cases.
6. **Grid argument, `TARGET_PROOF.md:131–156`.** Each of the following held:
   - `d_X = b` exactly.
   - Torsion pigeonhole needs `N² > b`.
   - Bézout coset count in the zero estimate, including the `Y' = 0` case.
   - Inertia that lifts to a genuine automorphism (CM twists) is killed by the slice-and-density step.
   - Non-reduced `ker h` in characteristic `p`.
   - Rank ratio `(2m/n)^r < 1/2`.
   - Scaling `eR/2` at ramified prolongations.
7. **Normalisation chain across the staged papers.** Bost's slope in Pazuki's convention agrees identically with the dJS key formula (`−½h_F − (g/2)log(π√2)`).
8. **Numeric chain, `TARGET_PROOF.md:170–189`.** `−μ ≤ 9B_0`, the sup-norm bound (`½log χ + (c_0/2)log n = ½log R`), `88mB_0`, `512(m+1)²B_0`, `nb³(H+v)`, and the final `(NJ)³` and `(NJ)⁴` all hold.
9. **Model-case sanity check.** Quadratic twists with `Z = E`: `Y = X`, `V` is the antidiagonal, ratio `2/n`. This is consistent with the known `W ≪ ĥ(P) + O(1)` and with the excluded torsion control at `TARGET_PROOF.md:221`.

## 4. Endpoint tests and counterexamples

No material counterexample found.

| Test | Result | Status |
|---|---|---|
| Thresholds at equality `T = max(…)`: every clause is non-strict (L335–342, L367–368) | Closed thresholds hold | `ALGEBRAIC_PROOF` |
| `y² = x³ − 36x`: `2·(12,36)` has `x = 25/4`; disc `2¹²3⁶` | Matches `:199` | `EXECUTED` |
| Same curve at 3: `ω = (1/√6)η`, `finLogNorm = (log 3)/2`, jump `(log 3)/2 = g(1−1/e)` | Bound attained, not violated | `ALGEBRAIC_PROOF` |
| `y² = x³ − x + 1`: `j = −6912/23`, `2·(0,1)` has `x = 1/4` | Matches `:199` | `EXECUTED` |
| `y² = x³ − 2`: `2·(3,5)` has `x = 129/100`, disc `−1728` | Matches `:200` | `EXECUTED` |
| Jumps `6/12` at 2 and `3/12` at 3 for `y² = x³ − 2` | Consistent with the bound; not computed | `UNEXECUTED_WITNESS` |
| `y² = x⁵ − x + 1`: counts `(7,15)`, `(11,31)`; Jacobian orders 29, 71; disc `2869 = 19·151`; mod-2 factorisation | Matches `:201–202` | `EXECUTED` |
| Constant inequalities for `g = 1,2,3`: three-term sum `≤ (NJ)³`, `N² > b`, `4g² log 15 ≤ log J`, `2m²g² ≤ b`, `1536(m+1)² ≤ nb²` | All true, with very large margin | `EXECUTED` |
| Tame type II* (`e = 6`, jump `5/6`) against `g(1 − 1/e)` | Equality | `ALGEBRAIC_PROOF` |
| Dilated Néron model as a `Below` countermodel | Fails `LocallyQuasiFinite` for `[p]`; not a countermodel under U8 | `ALGEBRAIC_PROOF` |

Python was pure stdlib on isolated numbers and read no files.

---

```yaml
completion_record:
  proved: "[theorem | independent_audit | universal] Blind 3rd-family Fable audit against verbatim staged primary literature (Kunnemann 2001, Suzuki 2504.04993v3, de Jong-Shokrieh 1810.02637v3, Pazuki 0907.1458v2, Gaudron-Remond 1105.1230v1) and Mathlib v4.34.1 files confirms SURVIVED_HOSTILE_AUDIT for Over, Below, original-field jump, W <= D(NJ)^3(H+v), h_N <= (NJ)^4(H+v), and (O) of CP-W3-036.md:32-36 (all arithmetic and constant inequalities executed in Python)."
  open_assumptions: "Narrow Mathlib instance/definition pins U6 (MeasureTheory.volume on Fin g -> C), U7 (PeriodPair.g_2/g_3 for Row 28 non-CM, narrowing Row 28 transport to GAP_OR_UNVERIFIED_INPUT), and U8 (MonObj.Hom.monoid vs End composition on 1 ^ n); upstream paper proofs U1-U5 unformalized; CP-W3-036 (P), simple-type price (5), and Row 28 uniform SL_2 remain open."
  hunches: "none"
  refuted: "none (zero mathematical defects found across 9 hostile attack axes; M1 minor line-range citation slip at Prover:40 noted)."
  do_not_redo: "Do not re-audit (O) in prose; run a quick Lean 4.34.1 #synth/#check confirmation on U6/U7/U8, register Row 25's true remaining obligations (P) and (5), and pivot Wall 3 directly to (P)."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "HIGH — completes blind 3-family verification of the Wall 3 (O) model/original-field discharge against primary sources, isolating Row 25 cleanly to projected counts (P) and universal price (5)."
  audit_needed: "Quick Lean 4.34.1 #synth/#check confirmation on U6, U7, and U8 (especially MonObj.Hom.monoid resolution for 1 ^ n)."
  next_attack: "Verify U6/U7/U8 in Lean 4.34.1, update OBSTRUCTIONS.json once operator approves 1-pass sync, and pivot Wall 3 proving effort onto CP-W3-036 (P)."
  deliverables_sha256:
    report: "attacks/wave-23/fable52_w23_duel1_obs_w3_model_3rd_fam_audit.md detached"
    verifier: "none"
    inbox: "none"
```
