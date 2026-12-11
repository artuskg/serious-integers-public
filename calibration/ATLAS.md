# Serious Integers Calibration Atlas (SI-01..SI-10)

Standing ground truth for screening proposed invariants, heights and conservation arguments before they use Lean, audit or 6 Pro slots. Pinned to `4f43998` (refreshed in place, capped at 10 controls). Checker: [`tools/check_calibration_atlas.py`](../tools/check_calibration_atlas.py) (Python stdlib + SymPy, no network, no LLM).

> **NOT YET REFUTED ≠ VALIDATED.** The checker only kills or downgrades. A survivor is `NOT_YET_REFUTED` or `CONDITIONAL_ON_LOWER_BOUND`, never `VALIDATED`, and survival is no evidence for a Gate-B verdict. Only contradictions, counterexamples and proved obstructions kill (*PLAN filter rule* *(private archive)*). Items marked OPEN are not ground truth.

Tags: `lean` kernel-checked module · `cert` exact certificate in a committed audit · `exact` recomputed by `--verify-atlas` · `num` numerical only · `cited` taken from the audit, not recomputed.

## Positive controls (a sound theory must reproduce these)

| ID | Object | Certified truth | Kills |
|---|---|---|---|
| SI-01 | Rate of `c*omega^m`, `omega = dx/2y`, base field against stable field | `y^2 = x^3 - x` at 2: 7/8 against 1/2, defect 3/8 (graded jump `I_1^8 != I_8`, `8 > 7`, `exact`; root-stack `R_{7/8} = Z_2[A,C]/(A^8-2C) = (O'[t])^{mu_8}`), and universal 7/8 across 100% of minimal `(III, v_2(Delta)=6, f_2=5, Sw_2=3)` curves over `Q_2` and `Q` (double-certified `4f3dced`/`e9289e1`, incl. `x^3-x+256`, `E_4`, `x^3+3x+8`); `x^3+x` has 5/6 (`II, 6`) and `x^3-x+2` has 1 (`II, 7`). `y^2 = x^3 - 2x` at 2: 5/4, exponent `ceil(5m/4)`, against 3/4, defect 1/2 (`lean` #77; non-constant `8(x^2+2)omega^4` beats constant at `m=4`, `6efb332`). All additive fibres at `p = 3` obey `base = stable + Sw_3/12` (`1/2` on `I_n^*`, `5/6` on `y^2 = x^3 + 27x + 18`, `43` models `cert`, W13); `y^2 = x^3 + 1` at 3: 1/4 equals stable (`exact`, N1) | Kodaira-only slopes (3/4 on `x^3 - x` is REFUTED); universal `Sw_p/12` at 2 (`+1/8` excess on `(III, 6)` stratum; `Phi = Q_8` explanation REFUTED by `x^3-2x` and `x^3+x`, triple-certified `1782802`/`90bb9c0`); global-CM-only `7/8`; ordinary tensor-power line bundles |
| SI-02 | T1 on `y^2 = x^3 - 2x` (`c4 = 96`, `Disc = 2^9`) | YES: discs with `|mu|^4` = 54191/20000 = 2.70955 (`cert`, W13-P04, formal = analytic suprema; tightening 6751/2500 complex, 13087/5000 real, 251/100 > equivariant 5/2). Universal ceiling tightened `529 -> 495 -> 438.1382` (`W12-P06`, `M_2 < 3.84731` vs `165/32` from `495`; `529` is `lean` #77). `495`-ceiling bracket [-0.929913, -0.768210] = `-1/4 log M - 3/4 log 2` at M = 165/32 and 6751/2500 (`exact`) inside #77 [-0.946520, -0.693147]; stable `h_Fal = -1.3105` lies outside | "T1 fails"; ceilings below `96 * 54191/20000`; T1 on `y^2 = x^3 - x` (`c4 = 48`) |
| SI-03 | 277.a.277.1: `y^2 + (x^3+x^2+x+1)y = -x^2-x` | `disc(h^2+4f) = 2^12*277`; one nonsplit node (22, 101) mod 277 of thickness 1, so nu = 1 and tau = rho(2,1) = 5/3 (`exact`). Archive kappa = detDegree(2) - detDegree(1) lies in (-5.3134, -3.6079) (`cert`, 28,411 squares, W10-05); W12-P14's [-4.8692, -3.9764] is `num`. `A* = kappa - (8/3) log 277` lies in (-20.3108, -18.6052), so A = 0 is admissible; #81 FormsLe constants (`lean`, Gate-B #27) | "kappa = 2g - 2 = 2": kappa < 0 < 2 = `deg omega_C`, and kappa is not the Arakelov `omega^2` (>= 0) |
| SI-05 | 11a1 and the A5 sign carrier | `a_2, a_3, a_5, a_7 = -2, -1, 1, -2`; 21 ordinary primes up to 100 (supersingular 2, 19, 29); `sum d_p = 527` with `d_p = ord(a_p mod p)`. `h = T^5-T^4-18T^3-15T^2+13T+3`, disc `41959^2`, oriented 5-cycle labels -, +, - at 5, 7, 11; the k-th power carries (k/5). On `35^3(6+T)dt` the valuations 4, 4 become 3, 3 over Q(sqrt 3), where 5 and 7 are inert; norm 42875/9 (all `exact`). Scores (2,1,1) for S and (2,1,2) for B (`cited`). `T-3`: `L(chi_3)/L(chi_3') = L(xi_1)/L(xi_2)` over `F_12` (unramified `L_h/F_12`, `D_41959 = C_3`, `9a206ef`/`e9289e1`); Dedekind join-meet CLOSED: `25/28` monomial (`3,241/3,481` entire), `3/28` (`240` pairs) reduce to `L(s, rho_4)` (torsion-free SNF, `6b532b5`/`9a206ef`/`e9289e1`) | Sign labels assumed stable under base change; conjugacy-invariant bi-prime kernels (`51dce55`); relative Habiro orders (`T-5`); half-plane holomorphy, zero-freeness, or finite order `< 1` without polynomial `|t|`-growth (`T-4`/`T-4^+`/`T-4^{++}`, `90bb9c0`) |
| SI-08 | Fermat septic X_7 | 147 lines, `L^2 = -5`, each meets 26; spectrum `21^1 (-7)^72 (-14)^18 0^56`, rank 91; `X_7(F_29)` has 3129 points, all on lines; 1029 smooth genus-4 space sextics from `7s^3 - 7s^2 + 1 = 0` (disc 49) form three orbits of 343, with 54 points over F_29 each (all `exact`, < 0.1 s). Degree table d = 1..6: 147, 0, 0, 343 plane quartics, 0, 147 pencils + 1029 sextics (`cited`; computer-assisted exhaustion, #83 is lean-helper QUALIFY) | Other ranks or counts; "one orbit of 1029" |

## Negative and anti-tautology controls (must yield no positive gain)

| ID | Trap | Certified truth | Kills |
|---|---|---|---|
| SI-04 | Four presentation traps, typed separately | (a) `j: Z[2i] -> Z[i]` is diag(1, 2) in bases (1, 2i) -> (1, i) and `[[1,-2],[0,2]]` in (1, 2i) -> (1, 1+i): index 2, Smith form (1, 2), trace discriminants -16 and -4 in every basis, while the entry sum (3 against 1) moves. (b) 8w4 = `8 omega^4` on `y^2 = x^3 - 2x`: REJECT over Q (`3 < 5 = ceil(5m/4)`) AND ALSO REJECT over the quartic field `Q_2(2^{1/4})` (`E_0 ~ Y^2 = X^3 - X` stays wild: `0/65,536` smooth mod-4 models and orthogonal-basis valuation `v(df/f) >= 9/16` gives `v(4) = 2 < 9/4`, slope `>= 13/16`, double-certified `987c4bd`/`51dce55`); ACCEPT only over a genuine good-reduction extension (e.g. adjoining 3-torsion `r, l` with `3r^4-6r^2-1=0`, `Disc' = 1`, `8 omega^4 = omega_good^4`). (c) Z = X - 2 with `Z = 2i x(P) x([1+i]P)`, `X = x(P)^2`: the CM [1+i]-graph Test-C kernel. (d) (X - Y^2)^2 + Y takes every integer, collides at (1, 0) and (-1, 0), survives every linear shear, and `X -> X + Y^2` turns it into `X^2 + Y`: the counterfeit for shear-restricted NoIntPairing (#86). All `exact` | Basis- or model-dependent gains; positive gain on any of the four; claiming `8w4` passes over `Q_2(2^{1/4})` |
| SI-06 | Labelled-jet carrier with d residue centres (a count, not a dimension) | Colength d*C(m+1,2); surviving rank `r = dh + j` costs `d*C(h+1,2) + j(h+1)` (d = 3, m = 4: 30, and 5 for r = 4); Hermite determinant `prod(b_k - b_i)^(m^2)` = 2^16 for b = (-1, 0, 1); a signed m-jet costs C(m+1,2) per prime (`exact`) | Gains linear in m against the quadratic jet cost |
| SI-07 | Known relations and false offsets | (a) `U = (2, 2)`, `2U = (9/4, -21/8)` and `-3U = (338, -6214)` on `y^2 = x^3 - 2x` lie on `37x + 2y = 78`: det 0 against permanent 223,860 < 4,849,845. The relation is the group law (P + 2P - 3P = O for every P), not a new one; flipping the ordinate gives 24,856. (b) CM: `E = E' = E_0` has no inert ordinary prime, so the sum is 0, refuting a universal `1/2 log X + O(1)`. (c) 11a1, not CM: the inert-ordinary offset at X = 1583 lies in (-0.899118, -0.899117), refuting F3's [-0.96, -0.90] for X >= 1250. (d) No base Frobenius over Z: `x -> x^p` is additive on F_p[t], not on Z; over F_11 the factors `1 ± sqrt5 T + 11T^2` share the F^2 polynomial X^2 + 17X + 121, so a quadratic constant-field extension is blind (`cert` W10-06). Calibration CLOSED (`7e02f1e`/`2d0be5a`: diagonal Jacobi duality on Fermat cubic fails on non-diagonal `y^2=x^3+x+1`) | "New" Test-C relations; universal offset laws; F_q[t] transfers that need a base Frobenius |
| SI-09 | Conservation instances | Test C: `[L:C] = [I:f(C)][N:N cap C]`, 1225 = 35 * 35 (#71); the product formula nets exactly 0 for every valuation-linear carrier, e.g. (5, 49, 54) (`exact`); factorial covolume `prod p^(v_p(N!))` (`cited`). "Net <= 0 for every prime-additive carrier" is FALSE unqualified and TRUE under quotient factorization + target normalization (`7e02f1e`/`2d0be5a`) | Positivity from valuation-linear carriers or normalized quotient-factorized additive carriers |
| SI-10 | Lower bounds | (a) Cusp family (1, N-1, N) and primitive `a+b=c`: two-sided `CanonicalLe` law `log H - 1/2 log(1 + log(H/delta)) + O(1)` (`2*pi*Phi_m <= J_m <= 72*pi*e*Phi_m` for all `m >= 3`, `0e1c084`/`6efb332`), so `DivisorFormsAt 0 3 <=> abc` on primitive triples while gap to `log N` diverges; exact cubic `B_3^(3/2) e^(h_3) = |abc|` (`6efb332`) refutes unrestricted blindness (bounded-oscillation functionals remain blind, plus fixed-finite-S blindness `29ce3c3`). (b) Deligne conservation family (`JoseBrox CP-077`, `Z^3` marks `e_1, n e_2 + e_3`, `I = 1`): `deg_hat(D) = -1/2 log(1+n^2) -> -infinity` (`exact`, double cross-family audit `3032095`/`9870f9a`). Unrestricted lower disc height is OPEN (STATUS) | Bounded-difference lower bounds; Deligne norm positivity without an independent lower bound; unconditional claims resting on uncertified bounds |

## Candidate schema (exactly these 15 lines; `--screen` rejects other keys)

```json
{
  "id": "example-01",
  "claim_type": "positivity",
  "scope": "conditional",
  "prime_additive": "none",
  "jet_symbol": "m",
  "gain_expr": "m^2*h",
  "cost_expr": "d*m*(m+1)/2",
  "certified_symbols": {"d": "residue_count_d"},
  "invariants": {"gl2z": "Abs(a*d-b*c)", "weierstrass": "mu^4*c4"},
  "wild_slopes": {"x3-x_p2": "7/8", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"},
  "trap_gains": {"ZX2": "0", "shear_quartic": "0", "8w4_Q": "0", "U2U-3U": "0", "cm_E0xE0": "0"},
  "offset_11a1_X1583": null,
  "assumed_lower_bounds": ["h > d/2"]
}
```

Values: `claim_type` is positivity, conservation, invariant or exploration; `scope` is unconditional or conditional; `prime_additive` is none, valuation_linear or nonlinear. Expressions use `+ - * / ^`, `log`, `sqrt`, `exp`, `Abs` and `pi`. `gl2z` is a function of the entries a, b, c, d of the matrix of j; `weierstrass` of mu, c4, c6, Delta; `offset_11a1_X1583` is null or `[lo, hi]`. `certified_symbols` binds symbols to registry bounds: `residue_count_d`, `jet_order_m`, `T1_hdisc_E0_lower`, `M77_height_lower`, `kappa_277a_lower`. Leave a field empty with `{}`, `[]` or null.

## Codes

| Code | Fires when | Control |
|---|---|---|
| `CONSERVATION_COLLAPSE` | a positivity claim has `prime_additive = valuation_linear`, or gain - cost is 0 or has a negative leading coefficient in m (or a limit <= 0) | SI-06, SI-09 |
| `BASIS_DEPENDENT` | `gl2z` differs across six bases of j, including (1, i) against (1, 1+i), or `weierstrass` moves under `mu -> u mu`, `c4 -> c4/u^4`, `c6 -> c6/u^6`, `Delta -> Delta/u^12` | SI-04 |
| `WILD_SLOPE_MISMATCH` | an in-domain slope differs from 7/8, 5/4 or 1/4 | SI-01 |
| `FALSE_POSITIVE_ON_TRAP` | a trap gain is > 0, or the 1583 offset interval misses (-0.899118, -0.899117) | SI-04, SI-07 |
| `UNPROVED_LOWER_BOUND_SMUGGLED` | the leading coefficient is not provably positive and depends on a symbol that is neither certified nor, for conditional claims, declared. Downgrade only: verdict CONDITIONAL_ON_LOWER_BOUND | SI-10 |

A nonlinear prime-additive carrier gets a note (Lane C is OPEN), never a kill.

## Typing notes

- `E_0` here is `y^2 = x^3 - 2x`; rows name curves by equation (`PLAN.md` now matches).
- kappa (SI-03) is a determinant-degree difference in archive metrics. It is neither `deg omega_C = 2g - 2 = 2` nor the Arakelov `omega^2`.
- X = 1583 is an 11a1 counterexample to F3's interval, not a CM point; the CM counterexample is `E_0 x E_0`. The trap CM_1583 is therefore split into `cm_E0xE0` and `offset_11a1_X1583`.
- The basis pair (1, 2+2i) -> (1, 1+i) gives diag(1, 2) again and cannot test invariance; use (1, 2i) -> (1, 1+i).

## Integration rule

1. Run `--screen` on every candidate before it receives a P0/P1 Lean, audit or 6 Pro slot; run `--verify-atlas` once per P2 hygiene sweep.
2. Only the four kill codes reject; the lower-bound code only downgrades scope; every survivor is logged as NOT_YET_REFUTED.
3. Lane E clean rooms never see this atlas or the checker until their seals and adjudication are locked.

## Run

`uv run --offline --with sympy python3 -B tools/check_calibration_atlas.py --verify-atlas` (or `--self-test`, or `--screen candidate.json`)

Exit 0: PASS, NOT_YET_REFUTED or CONDITIONAL_ON_LOWER_BOUND; 1: FAIL or KILLED; 2: invalid candidate. `--verify-atlas` also checks that this page still carries the key literals.

Sources: [STATUS](../STATUS.md) · [W10-05/06](../attacks/wave-10/fable_audit_w10_05_06.md) · [W11-03/04](../attacks/wave-11/fable_audit_w11_03_04.md) · [W11 synthesis](../attacks/wave-11/astra_w11_inspect_fable_post2am_and_synthesis.md) · [X_7](../attacks/wave-11/astra_audit_fable_x7_d6_classification.md) · [#82 smooth curve](../attacks/wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md) · [W12 P01-P08](../attacks/wave-12/fable_audit_w12_p01_p08_swarm.md) · [W12 P09-P15](../attacks/wave-12/fable_audit_w12_p09_p15_swarm.md) · [three pillars](../attacks/wave-12/astra_w12_three_pillar_common_object.md) · [Fueter-Polya](../attacks/wave-12/astra_w12_fueterpolya_4of5_lean.md) · [#81/#83](../attacks/wave-12/gateb_lean_audit_w12_m81_m83_m87_m88_fable.md) · [#84/#86](../attacks/wave-12/gateb_lean_audit_w12_m84_m86_fable.md) · [W13 j probe](../attacks/wave-13/carbon_audit_w13_p07_p08_blind_holdouts.md) · [W15R manifest](../attacks/wave-15r/w15r_p0_reset_manifest_astra.md) · [base Frobenius](../attacks/wave-06/alpoge_post_reread_carbon.md)
