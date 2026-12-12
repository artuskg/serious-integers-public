# CHECKPOINT — Twin B (overwritten at each milestone)

**Milestone.** Run complete: Phase 3 audit done, `FINAL_REPORT.md` and `MINING_INDEX.md` written. 12 December 2026.

## Current active object
The *cusp polar lattice*, in two windows:
- one cusp: `Λ_full(M)` = integral polar parts at `∞` of functions in `L(M·∞)` on `X_0(N)` (T1);
- all cusps: integral polar parts of `H^0(X_0(N), O(⌊κ·j^*∞⌋))`, i.e. order `≤ κQ` at the cusp of width `Q` (T9). Same number of functionals as the frontier's window at `κ = 1/3`.

## Surviving proved results (all in `LAB_NOTEBOOK.md`)
- T1 dictionary: pivots = Weierstrass gaps, semigroup and gonality constraints, `T_n` = class of `q^{-n}`.
- T2 Hecke dilations; height-preserving dilation at `p | N`.
- T3 eta-quotient relations.
- T4 `det Λ_full(M)^2 = det(C C^t)`, `v^2 = |disc T|`, corank-one identity.
- T5 targeted sandwich (also in the record, Wave 20 round 3, found independently).
- Lemmas A, B, D; T6 frame inequality at prime level in the literal window; T6' upper bound at every level.
- T7 covolume through the Petersson covolume of `S_2(Z)`.
- T8 `D_f(2B) ≥ (4π/3)^{1/2} c_0 ‖f‖` at prime level; collective sine `≥ 0.31`.
- T9 all-cusps tiling identity and frame inequality with constants `[1 − 3e^{-2π(√3−1)κ}, 3]` at every squarefree level.
- D-3 exact: ternary integral frames persist in the all-cusps window at the 8 levels without old forms.
- D-6 cusp separation inequality `ht_∞·ht_Q ≤ Q/N^2`; the one-cusp window has lower frame constant `O(p/N)` at composite level (`≤ 0.0059` at `N = 53,130`).
- S-4 separation table in positive characteristic.

## Dropped, with reasons
H-2 (priced Lagrange descent) and H-4 (two-cusp cocycle): fail the Euler-tail negative control. Echelon-shaped bases: refuted as a route by data.

## Open R-obligations (ranked)
R-9.1 integral all-cusps frames with old forms; R-2.1 weight-two covering radius; R-1.1 eta span for `ω(N) ≥ 3`; R-D2 order of `D_f` at the literal window; R-9.3 one-cusp window at composite level; R-9.2 threshold `κ_*`; R-3.2 source check of the recalled inputs of T7; R-1.2 non-Weierstrass for all squarefree `N`; R-4.1 `ThreeSets` over a fixed `F_p(t)`; R-5.1 weight-one analogue; R-6.1 decoy upgrade.

## Scripts (final consolidated run, all exit 0)
| script | digest line |
|---|---|
| `ms_engine.py` | self-test PASS |
| `s01_cusp_dictionary.py` | `DIGEST s01 a76f96df4e75b2e7` |
| `s02_eta_frames.py` | `DIGEST s02 e0666a1b07c58d1f` |
| `s03_covolume_pivots.py` | `DIGEST s03 e7d5a11afa54827b` |
| `s04_archimedean_sturm.py` | `DIGEST s04 8518aef7b133549f` |
| `s05_function_field_separation.py` | `DIGEST s05 0709b5f8f609af36` |
| `s06_decoy_semigroup.py` | `DIGEST s06 6cf197448e50f68a` |
| `s07_collective_angle.py` | `DIGEST s07 6e0869bd9026dfaf` |
| `s08_all_cusps_frame.py` | `DIGEST s08 ca980ec7ecbc1b4e` |
| `s09_all_cusps_integral.py` | `DIGEST s09 59209a89017b7fbb` |
| `s10_one_cusp_degeneration.py` (run after the consolidated pass) | `DIGEST s10 baa825e60b25e84c` |

## Next intended attack (for whoever resumes)
R-9.1: implement `W_Q` on `S_2(Z)` in `ms_engine.py` (new part `μ(Q)U_Q`; old part by the explicit degeneracy formulas, split by `ker(U_p^2 − 1)`), build the lattice of forms integral at every cusp, and rerun the packet census in the all-cusps window at all 67 levels below 120.
