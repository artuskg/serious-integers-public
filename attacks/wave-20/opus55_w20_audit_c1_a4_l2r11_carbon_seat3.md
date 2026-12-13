# Wave 20 · Independent Claude-family hostile audit of Coach 3 `C1`/`A4`, Astra Lane 2 R11 and Carbon Seat 3

**Opus 5.5 · 12 December 2026 UTC · Gate C: 0/6 · Research leverage: MEDIUM · Tally: `33 VERIFIED / 7 QUALIFIED / 0 REFUTED` (40 items).**

**Targets.** (1) `1f62ece`, [Coach 3 review](../coach_reviews/review_03_gpt_20261212.md) §1 `C1` (lines 11–50) and `A4` (lines 280–338), file SHA-256 unchanged at `HEAD`. (2) `c113d59`, [Astra R11 report](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md) and [verifier](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py) (SHA-256 `4add699e54d0620f1c11e242da6116f279bbbaef94d77a6707fcb728b1f352d3`). (3) `d88e7a0`, [Carbon Seat 3 report](carbon_w20_seat3_birch_stevens_dedekind_c2b_bridge.md) and [verifier](../checks/carbon_w20_seat3_birch_stevens_dedekind_c2b_bridge_check.py) (SHA-256 `4f735ea08a446ff42b017eaf7da9fe0fa81e0b8912c2dbe42a174e583e6cd63a`). This is the first cross-family audit of Seat 3. Schema: [v2](../../tools/LANE_COMPLETION_SCHEMA.md). Errata read through row 81 of the [live ledger](ACTIVE_ERRATA.md). No tracked file, no `statements_only.tar` and no `.lake` build was touched.

**Verdict.** No target contains a mathematical error that changes a load-bearing conclusion. `C1` and `A4` receive a third-family paper-level certification, with `A4` carrying two cited-input guards. Astra R11 §§1.1–1.3a, including the `>= r+1` twist theorem, the `2^r` mass bound and the Green-charge strengthening, re-derive cleanly. Seat 3 Theorems 1.1, 1.2, 1.3(A,B,D) and 1.4(1,2) hold and were recomputed from scratch on all five levels. There are four genuine qualifications on Seat 3. **(i)** At `N = 110` the Theorem 1.2(3) congruence factors through the minus *quotient* `H_1/H_1^+`, not through the minus *sublattice* `ker(1+*)`. On the sublattice the 2-primary part vanishes identically: the `n = 2` sector restricts to zero and the `n = 6` sector has image of index 2. **(ii)** The printed `Phi_Rad` includes `-3 sgn(c)`, which contradicts the eta multiplier used in the proof. The term cancels in every zero-sum combination. **(iii)** Obstruction C is an observation, not a theorem. **(iv)** The Decoy 3 reciprocity failure is a floating-point heuristic on a truncated divergent series.

## 0. Itemized verdict table

| # | Target | Claim | Verdict | Basis |
|---|---|---|---|---|
| 1 | `C1` | Mellin split `S_chi(u)` on `Re z = ±2`, reflection to the dual sum with multiplier `Q^{1-2 beta}` | VERIFIED | Re-derived; gamma ratio pole-free on `Re z >= 0`, `B = 40/l` shifts cost `X^{kappa B^2}` against `X^{-3lB/4}` |
| 2 | `C1` | `M_chi` multiplied before powering; `k`-th power large sieve gives `X^{max(2-(1-2d)kt, 2dkt)+6k eta} <= X^{1+2d+6k eta}` | VERIFIED | Both branches linear in `kt in [1,2]`; endpoints `1+2d` and `4d < 1+2d`; exact rational grid in verifier |
| 3 | `C1` | Transition and dual block exponents at most `1+2d+l+6 eta` | VERIFIED | Exact identities: both equal `1+2d+l` after inserting `X^{2ld}` (verifier, 499 × 3 exact rational cases) |
| 4 | `C1` | Radius-12 Blaschke/Harnack residue box with `X^{C_0}` edges and `kappa(T^2-4) > C_0+30` | VERIFIED | Jensen in radius 9, Harnack on radius 6, segment at distance `< 4.1`; poles of `b = V/G` lie in `0 <= Re <= 1` because gamma factors add |
| 5 | `C1` | `prod (S_h - e^{h z_lambda})` kills the residue polynomial; `|e^w-1| >= |w|/2`, `1+|e^w| <= 4`; conclusion (C1) | VERIFIED | `|hz| < 1` since `1+(T+1)^2 < (T+4)^2`; numerical minimum of `|e^w-1|/|w|` on the disk is `0.632 > 0.58 > 1/2`; annihilator replayed on jets |
| 6 | `C1` | Consequence margins at `.7205`: `6d < 1+a`, margin `.118005` | VERIFIED | Exact fractions |
| 7 | `A4` | Model `y^2 = x^3+3ax+2a`, `a = j/(1728-j)`, invariant `j`, nonsingular off `0, 1728` | VERIFIED | Exact identity `j = 1728a/(a+1)`; up to 200 random rational `j` |
| 8 | `A4` | Gaudron–Rémond source-`X` versus degree-`<= U` dichotomy, `C <= V` | QUALIFIED | Budget arithmetic verified for `g <= 64`. Requires GR Thm 1.4 in the form `deg <= kappa(target)` with target `X`; not re-read from the PDF here |
| 9 | `A4` | (A6) Baker–Petsche discrepancy across `1+J_i`, `max d_v`, `sum d_v/n_v^2` with `k_w = e(w/v) n_v` | VERIFIED | Aggregated coefficient on `(1/M)Z` equals exactly `1/(12M^2) >= 1/(4 pi^2 M^2)`; split reduction via `mu_ell`; 60-degree sector gives mean `>= cos 30°`; `10^4 d'^2 U < V^2` |
| 10 | `A4` | Integral blocks `P_i in M_{m_i}(Z)`, dual minimum `>= 1`, Hermitian Cauchy–Schwarz `h(bQ) <= (bP^{-1}b^t) C^2 h_A` | VERIFIED | `NS(E^m) = Sym_m(Z)` for non-CM `E`; Cauchy–Schwarz re-derived via `G' = QGQ^t` |
| 11 | `A4` | `Delta_F`-free ramification charge: étale minimal polynomial, inertia differences `R_sigma`, duplication inversion | VERIFIED | Unramified `B_0/F` outside discriminant and coefficient poles; `B_0/F` unramified so inertia lives in `Gal(L/B_0)` |
| 12 | `A4` | Literal closure of `LangSilvermanConjecture.lean` L348–377 (`LangSilverman`, `OverGround`, `HeightGap`) | QUALIFIED | `Generates` (L319–323, `End_K`-module density) handled correctly; packing and regulator arithmetic verified. The bad-place dictionary at potentially multiplicative places is inherited from R3 §3.3 item 4 (Künnemann strict model), not re-audited here |
| 13 | R11 | (1) primitive Gauss identity, (2) Euler recursion, `C_p` constant at every depth | VERIFIED | Re-derived; Gauss norms, imprimitive vanishing and additive expansion checked at seven prime powers |
| 14 | R11 | (3) at least `r+1` primitive twist poles via `prod (T_{U_i} - chi_i(U_i))` | VERIFIED | Faithfulness on `1+pZ`, `U_d = Phi_{a^2 d}(p) = Phi_{ad}(p^a) = 1 mod p^t`, coprimality via orders `a^2 > b-1`, Zsigmondy distinctness |
| 15 | R11 | (3) normalized mass `>= 2^r |C|^2` by orthonormal rows | VERIFIED | `sum* chi(u) conj chi(v) = h 1_{u=v}`, `qh = n^2`; Gram matrices equal identity numerically |
| 16 | R11 | 41959 certificate: `p = 28168922897` prime, 15 factors `Phi_{4d}(p)`, 32,768 numerators, at least 16 twists; also `(16,17)` | VERIFIED | Independent big-integer recomputation; distinctness modulo `2^89-1` and `2^107-1`; product divides `p^4620-1` and is below `p^4621` |
| 17 | R11 | §1.3 bounded two-period countermodel, `sum* |b|^2 <= q^{3-4 beta}` | VERIFIED | Parseval step re-derived (`R^*R = (q/n)I`); finite model replayed |
| 18 | R11 | §1.3a Coach `C2` verified with `c' = delta omega/(1-omega) - o(1)` | VERIFIED | Two-constants re-derived; disk bound uses `min(2, 2 pi n/q) << (n/q)^delta` |
| 19 | R11 | (5) Green-charge and (6) aligned-numerator strengthening | VERIFIED | `log|f| - sum m_a g(.,a)` subharmonic with unchanged boundary values; average of orthonormal rows has norm `M_0^{-1/2}` |
| 20 | R11 | §1.4 moving integral `g = 5` spectrum through 149 observations; height 13 separates only the frozen boxes | VERIFIED | Replay only: `--selftest` 166/166, `PASS`, 37 s on AWS. Not independently recomputed |
| 21 | R11 | §1.5 Seat 2 verdicts, order guard at `q = 3`, `ell = 5`, one-place `r^{-M}` obstruction | VERIFIED | Pigeonhole with `(r^3+1)^M` points and `floor(r^{3M/2})^2` cells; twist double pole from `chi^2 = chi_0` |
| 22 | R11 | "2h+1" improvement and "order-zero bounds with `gamma = 2,2,3`" | QUALIFIED | Count correct. For `y_2`, `y_{-4}` only the order-zero *lower* bound holds (`|y_2| -> 3/2`, `|y_{-4}| -> 3`); the collision argument uses only that half |
| 23 | Seat 3 | Thm 1.1(1) Betti integrality, lift independence | VERIFIED | `[tau_0] = {0,0} = 0`; classical (Manin) |
| 24 | Seat 3 | Thm 1.1(2) Voronoi involution (1.2) and parity (1.3) | VERIFIED | From-scratch Manin symbols, every unit `u/q` with `q <= 30` (`q <= 22` at 110), all five levels |
| 25 | Seat 3 | Thm 1.1(3) laws (1.4)–(1.6) | VERIFIED | (1.6) checked as an operator identity in `T_p`, `p in {2,3,5,7}`, `k = 1,2,3` |
| 26 | Seat 3 | Thm 1.1(4) transport (1.7), Decoy 5a annihilation, Hasse floor | VERIFIED | Single primes `23^2, 23^3, 149^2, 173^2, 107^2, 331^2` and the two-prime tensor `23^2 67^2` at `N = 11` |
| 27 | Seat 3 | Thm 1.2(1) homomorphism, oddness, `M_N = ⊗ (p 1; 1 p)` | VERIFIED | 60 random products per sector; Kronecker entries `N gcd(d,e)^2/(de)` |
| 28 | Seat 3 | Thm 1.2 definition of `Phi_Rad` with `-3 sgn(c)` | QUALIFIED | The eta multiplier fits `Phi_std = (a+d)/c - 12 sgn(c) s(d,|c|)` and rejects `Phi_std - 3` (four matrices). Harmless: the term cancels when `sum c_d = 0` |
| 29 | Seat 3 | Thm 1.2(2) naive `N = 110` jumps `[-109,…,109]`, gcd 1 | VERIFIED | Recomputed from Dedekind sums |
| 30 | Seat 3 | Thm 1.2(3) eigen-sectors and moduli `5, 3, 7, 13` and `5, 15, 6, 3, 2` | VERIFIED | Image gcds `gcd(12, p-1)` recovered (Mazur's `num((p-1)/12)`). The two unlisted sectors `(+,-,-)` and `(-,+,-)` have `(lambda, g, n) = (120, 24, 5)` and `(60, 12, 5)` |
| 31 | Seat 3 | Thm 1.2(3) "surjective functional on `H_1(X_0(N),Z)^-`" | QUALIFIED | True on the minus quotient `H_1/H_1^+`. On `ker(1+*)` at `N = 110` the `n = 2` sector restricts to zero and the `n = 6` sector to `3Z/6Z`; odd moduli stay surjective |
| 32 | Seat 3 | Thm 1.3 A: Legendre–Hodge (1.11)–(1.13), Bézout shift (1.14) | VERIFIED | Algebra re-derived with standard Legendre; `beta = -pi/A`; expansion of `w(delta)` re-derived |
| 33 | Seat 3 | Thm 1.3 B: 100% Fourier support at `q = 23, 31, 37` on `11a1`; (1.15) | VERIFIED | Own plus/minus eigen functionals: 22/22, 30/30, 36/36 with minimum moduli `0.600, 0.186, 0.200`; `[gamma_0^r] = r[gamma_0] != 0`, `R(gamma_0) = 8` |
| 34 | Seat 3 | Thm 1.3 C: integer-exponent annihilation | QUALIFIED | `d^k/dx^k(1) = 0` is an observation. It does not cover central-derivative (`(log q)^a`) twisted values, which are non-homological and routed to `C2B-2` |
| 35 | Seat 3 | Thm 1.3 D: `s(1,q)` denominators, `sum chi(u)s(u,q) = |B_{1,chi}|^2` | VERIFIED | Exact formula for `3 <= q <= 3000`; (1.16) at six primes |
| 36 | Seat 3 | Thm 1.4(1) `X_0(37)` cokernel `(Z/2)^2` and the unimodular collapse | VERIFIED | Index 4, rank 2 modulo 2, `a_2 = -2` on `ker(W-1)`, `0` on `ker(W+1)`. The collapse needs only a rational sublattice of rank `>= 1` |
| 37 | Seat 3 | Thm 1.4(2) clamped rank-`k` Samuelson bound and threshold `k/(D'-k)` | VERIFIED | Proof re-checked; 3,000 random spectra; witness converges to `1/14` at `D' = 15` |
| 38 | Seat 3 | Thm 1.4(3) Decoy 3 "fails `(G2)`" | QUALIFIED | The verifier compares a 120-term float truncation of a non-absolutely-convergent series against a `0.25` cutoff, with deterministic signs. Move to Bucket 2 |
| 39 | Seat 3 | `KC-6`/`KC-7` refutations | VERIFIED | `KC-7` exact; `KC-6` as scoped in Seat 3 §4 (homological single-integral evaluations at integer `s_0`) |
| 40 | Seat 3 | Verifier replay | VERIFIED | `1,133` checks, `34/34` mutations, under both `-B` and `-B -O`, about 2 s each on AWS |

## 1. LOAD-BEARING PROVED

All entries are audited statements of the targets. No new theorem is claimed.

- **`C1` [theorem | independent_audit | class].** For a fixed even icosahedral pair, base twist and `1/2 < Re rho < 1`, outside `O(X^{1+2d+eps})` prime-modulus pairs, a partner zero `b_chi(rho) = 0` forces more than `c log X` actual poles with `|Im(lambda-rho)| <= T+1` or `prod |lambda-rho|/(8(T+4)) <= X^{-eta}`. Items 1–6. The stated constant `1/2` in `|e^w-1| >= |w|/2` holds with room (`0.58`). The Consequence at `.7205` is verified exactly.
- **`A4` [theorem | independent_audit | class], conditional on the two cited inputs of items 8 and 12.** Under (A5), with either a geometric isogeny of degree `<= U` or `1+H_i <= U`, all three printed assertions of `LangSilvermanConjecture.lean` L348–377 hold with `B = V^{100g}`. The proof is correct line by line where it does not cite: model, small points (A6), block pullback, the inertia charge and the regulator and packing arithmetic.
- **Astra R11 (3) [implication | independent_audit | class].** Under full principal-part reciprocity, one conductor `q = p^k` carries at least `r+1` primitive twists with poles of order `>= l` at `rho`, and `q^{4 beta-2} sum* |b|^2 >= 2^r |C|^2`, with `log r ~ (log 2) log K/log log K`. At 41959 this is at least 16 twists and mass factor 32,768 [theorem | independent_audit | finite_test].
- **Astra R11 (5)–(6) and Coach `C2` [implication | independent_audit | class].** Including the sharper exponent `delta omega/(1-omega) - o(1)`.
- **Seat 3 Theorem 1.1 [theorem | independent_audit | universal]** (classical content, Manin and Mazur–Tate–Teitelbaum). This includes the vector transport (1.7) killing Decoy 5a.
- **Seat 3 Theorem 1.2 [theorem | independent_audit | class]**, read with the minus quotient. All seven sectors at `N = 110` have moduli `5, 5, 5, 15, 6, 3, 2` (ordering `(ε_2, ε_5, ε_11) = (-,-,-), (+,-,-), (-,+,-), (+,+,-), (+,-,+), (-,+,+), (-,-,+)`).
- **Seat 3 Theorem 1.3 A, B, D and Theorem 1.4(1)–(2) [theorem | independent_audit | class/finite_test].**

**Independent verifier.** [`opus55_w20_audit_c1_a4_l2r11_carbon_seat3_check.py`](../checks/opus55_w20_audit_c1_a4_l2r11_carbon_seat3_check.py), pure standard-library Python with no project imports. It builds integral relative homology of `X_0(N)` from its own Manin symbols, integral kernels and cusp test, for `N = 11, 37, 43, 53, 110` (ranks `3, 5, 7, 9, 37`, cusps `2, 2, 2, 2, 8`, closed ranks `2, 4, 6, 8, 30`). It records **257,840 positive checks** and **26/26 planted mutations rejected** (wrong Voronoi sign or inverse, wrong Ramanujan coefficient, dropped `+1` in transport, wrong Kronecker diagonal or eigenvalue, shifted naive jumps, a nonzero functional on `H^+`, `gcd(6,p-1)` moduli, a wrong `N = 110` modulus, a surjective claim on `ker(1+*)`, a cyclic `X_0(37)` cokernel, swapped denominator branches, nonzero even Dedekind transforms, unclamped Samuelson, shifted threshold, `+pi/A`, `h -> n` in orthonormality, an imprimitive annihilator, inclusion of `Phi_4(p)`, use of `Phi_{2d}`, constant `2/3` in `C1`, power range `kt <= 3`, a wrong `A4` model, coefficient `1/(6M^2)` and 120-degree sectors). It exits 0 under `-B` and `-B -O` (19 s and 24 s on AWS).

## 2. CONDITIONAL / PARTIAL / NUMERIC

1. **`A4` promotion gate.** Confirm from the source that Gaudron–Rémond (2014) Thm 1.4 bounds an isogeny `A* -> A` by `kappa(A)` with `A` the *target*, so `kappa(X)` applies with target `X`. Confirm also that R3 §3.3 item 4 (Künnemann strict semistable model) has a recorded audit at places of potentially multiplicative reduction. Until both are recorded, cite `A4` as `[theorem | independent_audit | class]` conditional on these two inputs.
2. **Seat 3 Theorem 1.2(3) at even moduli.** A statement on the sublattice `ker(1+*)` needs the 2-primary part handled separately. At `N = 110` it fails as computed (items 30–31).
3. **Seat 3 Decoy 3.** NUMERIC only. A proof requires a typed object with a level, or a non-truncated statement.
4. **R11 §1.4.** Replay certificate only (item 20). An independent recomputation of the 149 balls was not attempted.
5. **`C1` exceptional count.** The count is for pairs `(q, chi)` with `q` prime and `q ≍ X`. The uniformity in `u` relies on maximal partial sums. This is standard, but no explicit Rademacher–Menshov constant is written.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**0 REFUTED** against `1f62ece`, `c113d59` or `d88e7a0`. Proposed single-row errata for the ledger lead. No tracked ledger edit was made.

| Source | Claim | Verdict | Replacement or guard | Here |
|---|---|---|---|---|
| `d88e7a0` Thm 1.2(3) | Congruence factors through a surjective functional on the minus lattice `H_1(X_0(N),Z)^-` | QUALIFIED | Read as the minus quotient `H_1/H_1^+`. On `ker(1+*)` at `N = 110` the `n = 2` sector `(-,-,+)` is zero and the `n = 6` sector `(+,-,+)` has image `3Z/6Z`. The unlisted sectors `(+,-,-)`, `(-,+,-)` descend with `n = 5` (`lambda = 120, 60`; `g = 24, 12`) | items 30–31 |
| `d88e7a0` Thm 1.2 | `Phi_Rad = (a+d)/c - 12 sgn(c) s(d,|c|) - 3 sgn(c)` in the eta transformation | ERRATUM | Drop `-3 sgn(c)` in the eta formula. Every zero-sum `R_N^{(c)}` is unchanged | item 28 |
| `d88e7a0` Thm 1.4(3) | Decoy 3 provably fails `(G2)` | QUALIFIED | Float comparison of a 120-term truncation of a non-absolutely-convergent series with deterministic signs. Bucket 2 | item 38 |
| `d88e7a0` Thm 1.3 C / `KC-6` | Integer-exponent annihilation as a universal theorem | GUARD | Observation scoped to zeroth-order homological evaluations. It does not exclude central-derivative twisted values carrying `(log q)^a` | item 34 |
| `c113d59` §1.5 | "Order-zero bounds with `gamma = 2,2,3`" | GUARD | Only the lower half holds for `y_2`, `y_{-4}`. The `2h+1` count is unaffected | item 22 |
| `1f62ece` `A4` | Third-family promotion | GUARD | Record the Gaudron–Rémond target direction and the R3/Künnemann multiplicative-place audit before `STRENGTH_LEDGER.md` use | items 8, 12 |

## 5. DO-NOT-REDO & KILL CRITERIA

- Do not re-audit `C1` items 1–6, the R11 twist and mass theorems, or Seat 3 Theorem 1.1. All three are settled at paper level and in exact replay.
- IF a lane states a mod-`n` Eisenstein functional "on the minus lattice" with `2 | n` THEN specify quotient or sublattice and recompute the 2-part.
- IF a lane cites the Rademacher symbol THEN use `Phi_std` in transformation formulas and `-3 sgn(c(a+d))` only for the class-invariant `Psi`.
- IF `A4` is used beyond (A5) with an unbounded-height kernel THEN stop. The `C^2` pullback cost is unpaid (Coach 3 §2.6).
- IF a decoy verdict rests on a truncated float series THEN treat it as NUMERIC.

## Verification record

- AWS worker, fresh directory `w20_opus55_audit_c1_a4_l2r11_seat3`, staged by tarball. The SHA-256 of every staged file matched the local pins.
- Seat 3 verifier, `--selftest` under `python3 -B` and `python3 -B -O`: `PASS: 1133 exact checks verified, 34/34 mutations rejected, hygiene OK.`
- Astra R11 verifier, `--selftest` (venv with `python-flint 0.9.0`, `numpy 2.5.5`): `rejected 166 of 166`, `PASS`, exit 0, 37 s.
- Coach 3 embedded verifier V (extracted from lines 403–607, SHA-256 `ed9144ea6e8c0907f336fea8d91136407961e0feb3d39ed5f7ef1f029cca1781`; the `git show 16af57a:` blob was served from a staged copy with SHA-256 `9c6ddc621a81d43cb6227a6870491b9c926315bcdbac9ff933421bb07b4dac7a`): all printed lines reproduced, including `zero and nonzero [(27, 0), (8, 5), (9, 7), (21, 11), (1, 1)]` and `5 j models and 5 wrong models rejected`.
- Independent verifier above: exit 0 under `-B` and `-B -O`.

```yaml
completion_record:
  proved: "[theorem | independent_audit | class] Coach 3 C1 (outside O(X^(1+2d+eps)) pairs a partner zero forces > c log X poles or prod|lambda-rho|/(8(T+4)) <= X^(-eta)) and its .7205 consequence; Coach 3 A4 (all three LangSilvermanConjecture.lean L348-377 clauses under (A5)) conditional on two cited inputs; [implication | independent_audit | class] Astra R11 >= r+1 primitive twist poles and 2^r normalized mass at one conductor (41959: >= 16 twists, 32,768 numerators), C2 with c' = delta omega/(1-omega) - o(1) and Green-charge (5)-(6); [theorem | independent_audit | universal/class] Seat 3 Thms 1.1, 1.2 (minus quotient), 1.3 A/B/D, 1.4(1)-(2), recomputed from scratch on N in {11,37,43,53,110}."
  open_assumptions: "A4: Gaudron-Remond Thm 1.4 target direction and R3 section 3.3 item 4 (Kuennemann) at potentially multiplicative places; R11 section 1.4 replay-only; Seat 3 Decoy 3 numeric only; sublattice form of Thm 1.2(3) at even moduli."
  hunches: "none"
  refuted: "none against the targets. Qualified: Seat 3 Thm 1.2(3) on ker(1+*) at N=110 (n=2 sector zero, n=6 image 3Z/6Z), Phi_Rad -3 sgn(c) normalization, Decoy 3 float heuristic, Obstruction C scope; R11 order-zero gamma wording."
  do_not_redo: "Do not re-audit C1, R11 (3)/(5)/(6) or Seat 3 Thm 1.1. IF a mod-n Eisenstein functional with 2|n is stated on the minus lattice THEN specify quotient vs sublattice. IF a decoy verdict rests on a truncated float series THEN treat it as NUMERIC."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — third-family certification of C1/A4/R11 with zero refutations and one substantive 2-primary qualification of the Seat 3 congruence descent."
  audit_needed: "Confirm Gaudron-Remond 2014 Thm 1.4 direction and the R3/Kuennemann multiplicative-place audit before any STRENGTH_LEDGER.md promotion of A4."
  next_attack: "Bound the joint C1 opposite-pole statistic on one maximal C_r coset at beta=.795 by r X^(-delta) (Coach 3 section 2.1)."
  deliverables_sha256:
    report: "attacks/wave-20/opus55_w20_audit_c1_a4_l2r11_carbon_seat3.md 40ff436cc9971d33eceffcd5abc22c47e7a544672fc3dba754e54a0c180ee246"
    verifier: "attacks/checks/opus55_w20_audit_c1_a4_l2r11_carbon_seat3_check.py c7a1a36acb6ef2d42c57dc82f03bf94c882e1886b36c0c8c63e041540dc3d6d6"
    inbox: "wiki/inbox/20261212-193000_opus55-w20_audit-c1-a4-l2r11-seat3_7d2e.md d1539c16041563e7b032d79b663a0305e72f85be49387f66777d8d4c22298da6"
```

**Seal convention.** Replace the 64 hexadecimal characters on both the `report:` and `inbox:` lines by 64 zeros before hashing the UTF-8 LF bytes. The verifier digest is literal.
