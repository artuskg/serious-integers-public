# Opus W16 P0 probe: Adelic Witness Defect (Strand B) and the dyadic `E_ctrl` (Strand C)

**Date** 2026-12-11 · **Model** Opus 5.5, local SymPy and mpmath only (`$0` LLM spend) · **HEAD at freeze is `6b532b5`**. The probe started at `2ad7dc8`. Later commits add the atlas refresh, Lane A, the W16-6P2 and W16-6P3 prompts, Gate-B #30, Wiki v17, the W15R-B audit and Carbon Attack #1. The verifier pins each cited input by size and SHA-256. · **Verifier** [`opus_w16_adelic_witness_defect_and_ectrl_check.py`](../checks/opus_w16_adelic_witness_defect_and_ectrl_check.py) · **Anchors** [plan, Strands B and C](w16_foundational_attack_plan.md#L49-L50) · [Carbon §2B](carbon_review_w16_attack_plan.md#L33-L35) · [Carbon §3B](carbon_review_w16_attack_plan.md#L46-L50) · [atlas SI-01 to SI-03](../../calibration/ATLAS.md#L13-L15) · [SI-10](../../calibration/ATLAS.md#L27-L27) · [W15R audit §3.1 and §3.2](../wave-15r/opus_audit_w15r_01_05_p0_reset.md#L126-L154)

**Filter.** This report applies the Pure-Mathematical Filter Rule. Every row below is labelled PROVED, REFUTED, COMPUTED or OPEN. No archive statement is assumed. Archive line numbers refer to the files read in memory from the pinned TAR, `fc095790…f4a8`.

## 0. Verdicts

| # | Claim | Label | Stage |
|---|---|---|---|
| B1 | The archive chooses discs, forms and dlog witnesses place by place: `HeightLe` L58, `FormsLe` L100-102 and `IsIntegralForm` L92-93. `HeightLe` (L56-60) charges no discriminant of `E`. A discriminant enters only through the base field: `HeightWith` L310, `bound` L373, `DiscHeightAt` L379 and `Pair.conductor` L620. | COMPUTED (26 literals) | archive |
| B2 | **R1, archive-literal over `F = E = Q`.** `Δ_glob(m, Q/Q) = 0` on `y^2 = x^3 - x` and on `y^2 = x^3 - 2x`. The slope-realising witnesses are Q-rational. `FH_8 - 8 FH_1` equals `log 2` on `x^3 - x` and `6 log 2` on `x^3 - 2x`, whatever the archimedean area `A` is: the archimedean term is linear in `m` and cancels exactly. The graded jump survives. | PROVED for `x^3 - 2x` (Lean #77 `formsLe_exact`); derived for `x^3 - x` (C5 plus the #77 reduction, escalation A4) | si02, chart, cover |
| B3 | **R2, the ∀E normalisation of `HeightWith`.** The per-degree supremum over `E` of the FormsLe threshold is `-(m/2) log A - σ m log 2`, with `σ = v(Δ)/12` (1/2 and 3/4). It is linear in `m`, so `I_1^{⊗m} = I_m` at this level. It is attained at every good-reduction field, because `σ e_w = v_w(Δ)/12` is an integer there (`Δ = u^12 Δ_min` with `v_w(Δ_min) = 0`). Both curves give `-1.3105329259` per unit `m`, the atlas stable value. The jump is erased. | PROVED, given the cited good-field lattice | si02 |
| B4 | **R3, a single global scalar or a disc-charged field `E ≠ Q`.** A single scalar collapses by the product formula. Any `E ≠ Q` with `[E:Q] ≤ 8` pays at least `log(π/2) = 0.451583` per unit `m` by Minkowski's bound, which is `5.21 × log(2)/8`. The true quadratic minimum `½ log 3 = 0.549306` is `6.34×`. Fields wildly ramified at every place above 2 pay `≥ log 2` from 2 alone, `8×`. The stable field `L` pays `2.347580`, `27.09×` (`16×` from 2). The jump is swallowed. | PROVED (Minkowski, product formula) / COMPUTED | si02, atlas S5 S6 |
| B5 | The stable field of `y^2 = x^3 - x` at 2 is `L = Q(T)` with `27T^8 - 72T^4 - 16 = 0`, where `T` is the y-coordinate of a 3-torsion point. It is totally ramified at 2 (different exponent 16) and at 3 (exponent 7), so `|D_L| = 2^16 3^7`. | COMPUTED; good reduction at 2 over `L` is derived (§1.4) | si02 |
| B6 | The certified archimedean disc bracket on `y^2 = x^3 - 2x` is `h ∈ (-0.856704, -0.769056]`. Its width `¼ log(3.84731/2.70955) = 0.0876479` exceeds `log(2)/8 = 0.0866434` by `0.0010045` (interval arithmetic). At the current certification no comparison between Disc and Forms can resolve a 1-bit effect at `m = 8`. | COMPUTED | si02 |
| B7 | [Carbon Attack #1 L114](carbon_w16_bulk_coupling_5point_gate.md#L114-L114) says that the 1-bit gain at `m = 8` "is strictly swallowed by `SI-02`'s archimedean disc factor" `M_2 ≥ 2.70955` (`log_2 M_2^2 > 2.87` bits; `2.876` at the lower bound). `M_2` is a `HeightLe` constant and does not occur in `FormsLe`, whose archimedean part is exactly linear in `m`. | **REFUTED** in R1; true only in R3 | si02, atlas S4 S5 |
| B8 | **SI-10 `(1, N-1, N)`.** The forms bound splits into the valuation-linear finite part `log((N-1)/N)` and the archimedean part `log N - ½ log log(N/4) + ½ log(3/(2π))`. After the valuation-linear terms, the residual runs from `-0.325922` (`N = 10`) to `-1.787249` (`N = 10^8`), that is `3.76` to `20.63 × log(2)/8`. The gap to `log N` grows from `0.431282` to `1.787249`. | COMPUTED from the exact cited formulas | si10, atlas S7 S8 |
| B9 | **SI-03, 277.a.277.1.** `A_* ∈ (-20.31078, -18.60528)`, inside W10's `(-20.3108, -18.6052)`. The τ refinement saves `(1/3 + ε) log 277` over the ν inequality. Rebasing to `F'` of degree `n` changes the per-degree right side of the third inequality by `Σ_{𝔩 \| 277} (e f/n)(1/3)(1 - e^{-2}) log 277` plus `(2+ε)` times the rest of the discriminant over `n`; `ε` cancels exactly. `Q(√277)` costs exactly `¼ log 277 = 1.406004`. The cheapest fields in `{2, 277, ∞}` that split the node are `Q(√±2)`, at `(2+ε)(3/2) log 2 ∈ [2.0794, 3.1192]` per degree, against `(8/3) log 277 = 14.99738`. No rebasing lowers the bound. | PROVED (identity) / COMPUTED | si03, atlas S9 |
| B10 | **Bridge verdict.** Disc ⇒ Forms needs no independent archimedean sign: Lean #87 `ring_disc_to_forms` gives the constant `½ log(256/π)` through the archimedean area comparison and the finite-place bound. Forms ⇏ Disc: Lane A shows that holomorphic bounds miss the disc cut `log 9`, and SI-10 shows the gap tends to infinity. The residual is archimedean and not valuation-linear, and valuation-linear carriers collapse (atlas S5, S7). A global positivity bridge therefore needs archimedean input that finite-place data cannot supply. | PROVED as stated; **whether that input must be a curvature or Hodge-index sign is OPEN** | archive, si10, atlas |
| C1 | A minimal Weierstrass model over `Q_2` with data `(III, v(Δ) = 6, f_2 = 5, Sw_2 = 3)` is the same as `y^2 = x^3 + Bx + C` with `B ≡ 3` and `C ≡ 0 (mod 4)`, up to changes with `u = 1`. | PROVED (case analysis; exhaustive check mod 64) | classify |
| C2 | On this class `v_2(j - 1728) = 2 v_2(C) + 4 ≥ 8`, or `j = 1728`. No curve in the class has `j ≢ 1728 (mod 256)`. The class is exactly the mod-4 disc of `x^3 - x`, so an out-of-disc `(III, 6, 5, 3)` control does not exist. | PROVED | classify |
| C3 | Carbon's controls are not of type `(III, 6, 5, 3)`. `y^2 = x^3 + 2x^2 - x` is `(II, 7, 7, 5)` with `v_2(j - 1728) = 5`. `y^2 = x^3 - 3x + 4` is `(II, 6, 6, 4)` with `v_2(j - 1728) = 8`. Both also have `j ≡ 1728 (mod 16)`. | REFUTED as controls | classify |
| C4 | Class I (full 2-torsion over `Q_2`) holds exactly when `v_2(C) = 2` and `B ≡ 3 (mod 8)`, or when `v_2(C) ≥ 3` and `B ≡ 7 (mod 8)`. | PROVED | classify |
| C5 | **`α(E, 2) = 7/8` for every Class I curve.** The lower bound comes from the branch of slope −1/4: `e = 8`, rates 7/8 and a valuation basis of 8 residues. The upper bound comes from the three witnesses `y`, `u` and `v`. The perturbation `(p0, p1) ∈ (4Z_2)^2` changes `P` only by multiples of 8 and `Du` only by a term of value at least 3/2. | **PROVED** (the valuation-basis lemma is cited) | chart, branch, cover |
| C6 | `α = 7/8` for `y^2 = x^3 - x + 2^k` for every `k ≥ 3`. It also holds for two non-CM controls, `y^2 = x^3 + 3x - 4` (`j = 1728/5`) and `y^2 = x^3 - 21x - 20` (`j = 21952/9`). Both sit at the minimum distance `v_2(j - 1728) = 8`, and both have `B ≢ 15 (mod 16)`, so neither has a model `y^2 = x^3 - x + C'` over `Q_2`. `2^3 ω^4 ∉ I_4` and `2^4 ω^4 ∈ I_4`. | PROVED | classify, chart, cover |
| C7 | **Class II** (`E_4 = x^3 - x + 4`, `x^3 + 3x`, `x^3 - 5x`, `x^3 + 3x + 8`): the uniform chart is obstructed. Both odd roots are `≡ ±1 + 2ζ (mod 4)` in `Z_4`, so `v_2(p1) = 1`, and the chart perturbation has value exactly 1/2, below 9/8. | PROVED (obstruction); **α OPEN here** | branch |
| C8 | Within Class I, 7/8 is not an artefact of deep 2-adic proximity to `j = 1728`, because the uniform proof covers curves at the minimum distance 8. The remaining discriminating test is Class II. | PROVED (Class I) / OPEN (Class II) | — |

## 1. Strand B: the Adelic Witness Defect

### 1.1 Definition and the three readings

`D` is the derivation dual to `ω = dx/2y`. For a finite place `w` of `E` (residue characteristic `p`, `w(p) = 1`) put `α_w = sup_W inf_f W(Df/f)`, where `W` runs over the valuations of the function field that extend `w`. The **local** exponent `I_m^loc(w) = ⌈α_w^loc e_w m⌉` takes `f` over the completed function field. The archive's own exponent `I_m^glob(w)` takes `f` in `Subfield.closure A`, that is in global functions over `E` (L92). Since the archive's witness condition is `O.valuation η ≤ O.valuation(u'/u)^m` with `u' = d u/dX` (L93), writing `η = c h^m` with `ω = h dX` turns it into `v(c) ≥ m W(Du/u)`. Hence

`Δ_glob(m, E/F) = (1/[E:Q]) Σ_w f_w (I_m^glob(w) - I_m^loc(w)) log p_w + charges`,

and the dyadic graded gain at the level of `E` is `G_m(E) = (1/[E:Q]) Σ_{w|2} f_w (m ⌈α_w e_w⌉ - ⌈α_w e_w m⌉) log 2`. The brief's question is whether `G_8` survives the charges. The archive admits three readings of the charges:

- **R1, archive-literal.** No charge: discs, forms and witnesses are chosen per place, and `HeightLe` charges no discriminant of `E` (B1).
- **R2, the ∀E normalisation.** `HeightWith` (L306-310) needs `FormsLe m (extend A E) (m [E:F] bound)` for every `E`, so the binding threshold is the per-degree supremum over `E`.
- **R3, the single-tuple reading of Carbon's wall 1.** One global tuple serves `{2, ∞, poles}`, or using `E ≠ Q` costs `(1+ε)(1/[E:Q]) log |D_E|`, the `DiscHeightAt`/`conductor` normalisation.

### 1.2 SI-02: exact comparisons

Points on `E_0: y^2 = x^3 - 2x` with `P = (-1, 1)` and `f = x^2/2`. Translation by `P` is a Q-automorphism that preserves `ω`: the verifier checks `D(x∘τ_P) = 2 (y∘τ_P)` modulo the curve. A rescaled expansion parameter changes `HeightLe` by `Σ_v log |c|_v = 0`. Every threshold below is therefore the same at `nP` for every `n`.

| n | `nP` | `f(nP)` | `v_2(x)` | `v_2(f)` | `h(f)` |
|---|---|---|---|---|---|
| 1 | `(-1, 1)` | `1/2` | 0 | -1 | 0.693147 |
| 2 | `(9/4, -21/8)` | `81/32` | -2 | -5 | 4.394449 |
| 3 | `(-1/169, 239/2197)` | `1/57122` | 0 | -1 | 10.952945 |

FormsLe thresholds over Q, `FH_m = -(m/2) log A - ⌈α m⌉ log 2`. The areas are `A(x^3 - x) = ϖ^2 = 6.875185818` and `A(x^3 - 2x) = ϖ^2/√2 = 4.861490514`. The lemniscate constant `ϖ` is checked by AGM, by Gamma and by quadrature.

| Curve | α (base) | σ (stable) | `FH_1` | `FH_4` | `FH_8` | jump bits `m = 4, 8` | R2 per unit `m` |
|---|---|---|---|---|---|---|---|
| `x^3 - 2x` (SI-02) | 5/4 | 3/4 | -2.176967 | -6.628426 | -13.256852 | 3, 6 | -1.310533 |
| `x^3 - x` (7/8 curve) | 7/8 | 1/2 | -1.657107 | -6.628426 | -12.563705 | 0, 1 | -1.310533 |

`FH_1(x^3 - 2x)` equals the Lean value `-½ log 𝒜 - 2 log 2 = -2.176966901611` ([#77 audit](../wave-11/gateb_lean_audit_w11_m77_m79_fable.md#L231-L248)). The R2 column equals the kernel-separated stable expression `-1.310532925912` on both curves, which are twists of each other over `Q(2^{1/4})`.

**Decision on "strictly swallowed".** In R1 the jump is not swallowed. It is exact over Q (`log 2` on the 7/8 curve) and Lean-backed on SI-02's own curve (`6 log 2`). It is erased in R2 and swallowed by a factor of at least `5.21(1+ε)` in R3. It sits `0.0010045` below the current archimedean resolution (B6). The comparison in Carbon Attack #1 L114, 1 bit against `log_2 M_2^2 ≥ 2.876` bits, sets a FormsLe rounding gain on `x^3 - x` against an `m`-independent `HeightLe` constant on `x^3 - 2x`. In R1 it is a category error.

### 1.3 SI-10 and SI-03

| `N` | `log N` (disc) | forms bound | finite part | residual | gap | residual / `log(2)/8` |
|---|---|---|---|---|---|---|
| 10 | 2.302585 | 1.871303 | -0.105361 | -0.325922 | 0.431282 | 3.76 |
| 10^2 | 4.605170 | 3.640971 | -0.010050 | -0.954148 | 0.964199 | 11.01 |
| 10^4 | 9.210340 | 7.812007 | -0.000100 | -1.398233 | 1.398333 | 16.14 |
| 10^8 | 18.420681 | 16.633431 | -1.0e-8 | -1.787249 | 1.787249 | 20.63 |

The finite part equals `Σ_p (v_p(N-1) - v_p(N)) log p` (checked by factorisation). The formulas are from [Gate-B #26](../wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md#L120-L124), and `𝒜_3 = 24.32588479218808` is reproduced. The finite-place supremum there is attained by the global numerators `1` and `t^m`, so `Δ_glob = 0` at the finite places in R1. Everything beyond the valuation-linear terms is archimedean.

| SI-03 rebasing `F'` | 277 | per-degree change, ε = 0 | ε = 1 |
|---|---|---|---|
| `Q(√-1)` | split | 1.386294 | 2.079442 |
| `Q(√2)`, `Q(√-2)` | inert (node splits) | 2.079442 | 3.119162 |
| `Q(√277)` | ramified | 1.406004 = ¼ log 277 | 1.406004 |
| `Q(√-277)` | ramified | 2.792299 | 3.485446 |
| `Q(√±554)` | ramified | 3.485446 | 4.525167 |
| totally ramified at 277, degree `e = 2..8` | ramified | 277 part only: `(1/3)(1 - e^{-2}) log 277`, from 1.406004 to 1.845381 | same, plus `(2+ε)/e` times any other discriminant |

The values `A_*`, `κ` and `ρ(2,1) = 5/3` are from the [W10 audit](../wave-10/fable_audit_w10_05_06.md#L205-L205). The per-prime identity `(2+ε)(e-1) + ρ(2,e) + ε - e(5/3+ε) = e/3 - 1/(3e)` is checked symbolically. It uses the classical thickness rule `ν(F') = e ν`, which is the QUALIFIED dictionary of W10 §6.5. In contrast to SI-02, the local τ saving `(1/3) log 277 = 1.874673` exceeds the archimedean κ bracket width 1.7055.

### 1.4 The stable field and the bridge

`T` is the y-coordinate of a 3-torsion point, because `Res_x(3x^4 - 6x^2 - 1, y^2 - x^3 + x)` is proportional to `27y^8 - 72y^4 - 16`. The Eisenstein generators `Π_L` at 2 and `1/(3T^3)` at 3 have discriminant valuations 16 and 7, and `disc(27T^8 - 72T^4 - 16)` has no other prime, so `|D_L| = 2^16 3^7`. Good reduction at 2 over `L` is derived as follows. Inertia acts on `T_3 E` through a finite group `Φ`, which embeds in `Aut E[3]` and in the automorphism group of the reduction (order 24, `j = 0` in characteristic 2) by Serre–Tate. The CM is by `Z[i]` and 3 is inert in `Q(i)`, so the inertia group of `Q_2(i)` acts through `(Z_3[i])^× = μ_8 × (1 + 3Z_3[i])`. The second factor is torsion-free, so the image of that inertia group in `Φ` has order dividing 8. The image has index at most 2 in `Φ`, so `|Φ|` divides `gcd(16, 24) = 8`. A 3-torsion point is rational over `L`, and the cyclotomic character mod 3 is unramified at 2, so `I_L` acts unipotently on `E[3]` with order dividing 3. Hence it acts trivially. The good-field lattice ([Gate-B #26](../wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md#L116-L116)) then gives threshold `m e_w/2`. Base-change monotonicity `α_{E'} ≤ α_E` holds because the witness set grows and the valuations restrict. It gives `α_w ≥ σ` for every `E`, which is B3.

Bridge: [`ring_disc_to_forms`](../wave-12/gateb_lean_audit_w12_m81_m83_m87_m88_fable.md#L206-L214) proves Disc ⇒ Forms with `½ log(256/π)`. [Lane A](astra_w16_lane_a_dlog_cone_unification_lean.md#L3-L3) refutes the converse with exact disc cut `log 9`. The Strand B question is therefore not "does Disc⇒Forms need a curvature sign" (it does not) but "what archimedean input closes Forms⇒Disc". No finite-place witness data can, and the remaining question is OPEN.

## 2. Strand C: the dyadic `E_ctrl`

### 2.1 Classification (C1–C3)

For additive reduction `c_4 ≡ a_1^4 ≡ 0 (mod 2)`, so `a_1` is even. The steps `s = -a_1/2` and `t = -a_3/2` (with the singular point at the origin) and `r = -a_2/3` give a short model over `Z_2` with `u = 1` and the same `Δ = -16(4B^3 + 27C^2)`. Then `v(Δ) = 6` holds exactly when `C ≡ 2 (mod 4)` with `B` even, or `C ≡ 0 (mod 4)` with `B` odd. In Tate's steps the first case and `B ≡ 1 (mod 4)` give `a_6 ≡ 2 (mod 4)`, type II. For `B ≡ 3 (mod 4)`, after `x ↦ x + 1`, `b_8 ≡ -4 (mod 8)`, type III, so `f = 5` and `Sw = 3` by Ogg. Every quantity involved depends on `(B, C) mod 8`, and all 4096 pairs mod 64 agree. From `j - 1728 = -1728 · 27C^2/(4B^3 + 27C^2)` and `v(4B^3 + 27C^2) = 2`, `v_2(j - 1728) = 2v(C) + 4 ≥ 8`.

### 2.2 Class I: α = 7/8 uniformly (C4–C6)

**Chart.** In Class I the even root has `v(r_0) = v(C) ≥ 2`, so one odd root satisfies `r_1 ≡ 1 (mod 4)`. Put `t = x - r_1`. Then `y^2 = t^3 + (3 - p_1)t^2 + (2 - p_0)t` with `p_1 = 3(1 - r_1)` and `p_0 = 2 - 3r_1^2 - B`, both in `4Z_2`; `x^3 - x` is `p_0 = p_1 = 0`. On the W15R-02 chart `u = (y - t - t^2)/t^2`, `v = t - u^2`, `q = v^2/u^5`, the curve is `t · rel = 0` with `rel = C_0 + p_1 t + p_0`. Modulo `rel`, `Du = -4(1+t)/t^2 - u^2 t/(1+t) + (p_0(2+3t) + p_1 t(1+2t))/(t^2(1+t))`; the opposite sign is rejected as a control.

**Lower bound.** The reduction gives `A - A_0 = p_0 + p_1 u^2` and `B - B_0 = p_1`. `P = A^2 - q u^5 B^2` has degree 19 in `u` with leading coefficient `-q^3`, and `P - P_0` has every coefficient divisible by 8. The hull `(0,2)-(8,0)-(19,0)` and the residual `T^2 + 1`, a square in characteristic 2, are unchanged. `u` has one pole, of order 3 at `T = (r_1, 0)`, and `u(O) = -1`. `q` has 19 poles: 15 at the zeros of `u`, where `t ≠ 0` because `v(p_0 - 2) = 1`, and 4 at `O`. Since `gcd(3, 19) = 1`, `u` generates the function field over `Q_2(q)` and `P` is its minimal polynomial. The valuations extending the Gauss valuation (`w(q) = 0`) with `w(u) = 1/4` therefore correspond to the factors, over the completion, of the degree-8 part of `P` on the slope −1/4 segment. On each of them `v^2 = q u^5` forces `w(v) = 5/8`, so `e = 8`: the segment is a single place `W`, with `f = 1`. On `W`: `w(u) = 1/4`, `w(v) = 5/8`, `w(t) = 1/2`, `w(t^2 - 2) ≥ 2`, `w(N) = 17/8` with `N = (t^2-2)^2 + 8t(1+t) - vt^3`, `w(Du) = 9/8` and `w(perturbation) ≥ 3/2`. The rates `Du/u`, `Dv/v` and `Dq/q` are all exactly 7/8, and `{a w(u) + b w(v) mod 1}` gives the 8 residues. The valuation-basis argument of *W15R-02* *(private archive)*, audited for `E_0` and `E_2` in the [W15R audit](../wave-15r/opus_audit_w15r_01_05_p0_reset.md#L50-L61), then gives `W(Df/f) ≥ 7/8` for every `f`.

**Upper bound.** Here `v(a) = 0` and `v(b) = 1`. The witness `y` covers `w(t) = τ ≠ 1/2` with `W(Dy/y) ≤ τ/2, τ, 1 - τ, (1 - τ)/2` on the four pieces, which is always below 1/2. The witness `u` covers `w(t) = 1/2` with `w(u) = μ ≠ 1/4`, where `W(Du/u) = min(1, 1/2 + 2μ) - μ < 3/4`. At `w(u) = 1/4` and `w(v) = 1/2 + s`, the bound is `min(3/4 + s, 1 - s) ≤ 7/8`, with equality only at `s = 1/8`. So `α = 7/8`. At `m = 4` the exponent is `⌈7/2⌉ = 4`, which separates 7/8 from 3/4.

### 2.3 Class II and W16-6P1 (C7, C8)

Let `r_1 = a + bζ ∈ Z_4` (`ζ^2 + ζ + 1 = 0`) be an odd root with `b ≠ 0`. From `r_1 + σ(r_1) = 2a - b = -r_0 ≡ 0 (mod 4)`, `b ≡ 2 (mod 4)`. Hence `1 - r_1 = 2 · unit`, so `v(p_1) = 1` and `v(p_0) ≥ 2`. The perturbation then has value exactly 1/2 and `Du/u` falls to 1/4 in this chart. For `E_4` this is the chart break of the [W15R audit §3.2](../wave-15r/opus_audit_w15r_01_05_p0_reset.md#L146-L148); the argument above extends it to all of Class II. The roots mod 4 of `E_4`, `x^3 + 3x`, `x^3 - 5x` and `x^3 + 3x + 8` are `(1,2)` and `(3,2)`, by brute force over `Z_4 mod 16` justified by Hensel. Over `Q_2`, the family `x^3 - x + C'` is exactly the part of the class with `B ≡ 15 (mod 16)`, since `(Z_2^×)^4 = 1 + 16Z_2`. *W16-6P1* *(private archive)* (unaudited) claims 7/8 on that family, including `E_4`; its "outside-family" control `x^3 - x + 12` (*L377-L380* *(private archive)*) lies inside the mod-4 disc. If W16-6P1 survives audit, the open set is Class II with `B ≢ 15 (mod 16)`. Examples are the non-CM `y^2 = x^3 + 3x + 8` (`j = 1728/17`) and the CM curves `y^2 = x^3 + 3x` and `y^2 = x^3 - 5x`.

## 3. Atlas screens

Each spec is screened by `uv run --offline --with sympy python3 -B tools/check_calibration_atlas.py --screen <spec>` inside `tempfile.TemporaryDirectory()`.

| Spec | Encodes | Verdict | Codes | Exit |
|---|---|---|---|---|
| S1 `w16-s1-classI-dyadic-slopes` | slopes 7/8, 5/4, 1/4; `8w4_Q` gain 0 | NOT_YET_REFUTED | — | 0 |
| S2 `w16-s2-stable-half-as-base-slope` | stable 1/2 claimed as the base slope | KILLED | WILD_SLOPE_MISMATCH | 1 |
| S3 `w16-s3-2cube-w4-accepted` | `2^3 ω^4` accepted | KILLED | FALSE_POSITIVE_ON_TRAP | 1 |
| S4 `w16-s4-r1-jump-over-Q-no-charge` | R1: gain `m log(2)/8`, no charge | NOT_YET_REFUTED | — | 0 |
| S5 `w16-s5-r3-single-scalar-carrier` | R3: valuation-linear single scalar | KILLED | CONSERVATION_COLLAPSE | 1 |
| S6 `w16-s6-r3-minkowski-disc-charge` | R3: gain against `m log(π/2)` | KILLED | CONSERVATION_COLLAPSE | 1 |
| S7 `w16-s7-si10-residual-from-finite-places` | SI-10 residual via a valuation-linear carrier | KILLED | CONSERVATION_COLLAPSE | 1 |
| S8 `w16-s8-si10-archimedean-gap-conditional` | SI-10 gap, nonlinear, declared `N >= 10` | NOT_YET_REFUTED | — | 0 |
| S9 `w16-s9-si03-ramified-rebasing` | `(3/4 + e/2) ℓ` against `(2 + e) ℓ/2` | KILLED | CONSERVATION_COLLAPSE | 1 |

## 4. Limitations, open questions and escalation

- **OPEN:** `α` on Class II. The chart obstruction is proved, not the value. The W16-6P1 claim for `B ≡ 15 (mod 16)` is unaudited.
- **OPEN:** whether the archimedean input that closes Forms ⇒ Disc must be a curvature or Hodge-index sign (B10).
- **OPEN:** the W15R-B audit's Strand B question on the extremal constant of the disc−ψ defect on `nP` ([W15R-B audit L137](../wave-15r/opus_audit_w15r_06_10_p0_reset.md#L137-L137)) is not tested here.
- **Cited rather than re-proved:** the valuation-basis lemma, the good-field lattice, `M_2 < 3.84731` (W12-P06 via the atlas; the Lean ceiling is 529), and the SI-10 and SI-03 formulas. The upper cover is written for valuations of rank one with `w(2) = 1`.
- **Derived rather than formalised:** the `x^3 - x` analogue of #77's threshold formula, and good reduction over `L`. Only quadratic fields and fields totally ramified at 277 are tabulated for rebasing; the per-prime identity covers the rest.
- **Escalation (A), technical uncertainties:**
  1. the valuation-basis lemma for the perturbed Class I family;
  2. the rank-one restriction;
  3. good reduction over `L`;
  4. the `x^3 - x` analogue of `formsLe_exact`;
  5. the thickness rule `ν(F') = e ν`.
- **Escalation (B), high-impact claims for second-family verification:**
  1. C5, the uniform Class I theorem;
  2. C1 and C2, the class is the mod-4 disc;
  3. B7, the refutation of Carbon Attack #1 L114 in R1.

## 5. Custody, timings, privacy

The verifier pins 15 inputs and the TAR by size and SHA-256 and checks 41/41 archive files byte-identical to the TAR, read only. It writes nothing except an explicitly requested checkpoint. Command: `uv run --offline --with sympy python3 -B attacks/checks/opus_w16_adelic_witness_defect_and_ectrl_check.py [--stage S] [--checkpoint F] [--resume] [--selftest]`.

| Item | Value |
|---|---|
| Verifier size (bytes) | 60642 |
| Verifier SHA-256 | `6f8dd08f00f4cbbb6805875a2ef85f0a7d55398c06e49cb83b439506beda6935` |
| Stages | 11/11 PASS in about 0.7 s; every stage under 0.5 s, each under its own 15 s alarm |
| Self-test | 21/21 mutation and resume controls PASS in about 0.3 s |
| Resume | a `--resume` from a written checkpoint skips the 10 PASS stages and reruns privacy |
| Privacy | the case-insensitive brief scan has 0 hits on the verifier, this report and the wiki entry |
| Shell `rm` | none; scratch files stay outside the repository |
| Commits | none; nothing staged, committed or pushed |
