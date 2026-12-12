# Opus 5.5 cross-family audit of the W18–W19 flagship Astra results: the E^12 height bridge and Artin compensation, torsor floors, the Z5 census and K_qual 22

Pinned at `7cf4cd524ce295cae0eeb751a5f4129eefae06a2`. This is the second-family (Opus 5.5) Dual-List audit of five flagship Astra results. Every number in the census was recomputed from the abc triples with code written for this audit. No Astra checker code was imported or run. No `lake`, `lean`, `leanchecker` or `.lake` access was used.

| Block | Audited object | Claims | VERIFIED | QUALIFIED | REFUTED |
|---|---|---:|---:|---:|---:|
| 1 | [`0d94629`](astra_w19_global_e6_faltings_and_nonlinear_artin.md): ground-field Faltings height, the E^12 identity, strata, gluing; Artin compensation and countermodels | 19 | 17 | 2 | 0 |
| 2 | [`8d84bc4`](astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0.md) + [`39e59bb`](astra_w19_weil_chatelet_torsors_and_open_endpoints.md): torsor floors, K3 slopes, signed Fermat, Bolza, mixed Raynaud bound | 18 | 12 | 6 | 0 |
| 3 | [`9816652`](astra_w19_z5_high_quality_abc_congruence_anatomy.md): ABC congruence localization and the exact Z5 census | 21 | 16 | 5 | 0 |
| 4 | [`422b460`](../wave-18/astra_w18_geometric_core_collapse_and_polyval.md) + [`46f55d9`](astra_w19_frontier13_fewifbelow_torsioncm_zilberpink.md): Heights ⇒ Conjecture, the register, SectorPacking, FewIfBelow | 12 | 9 | 3 | 0 |
| **Total** | | **70** | **54** | **16** | **0** |

**Verdict.** There are no refutations. Every recomputable number matches the report except one factual sub-claim, which is false but harmless: at 81+175=256 the fibre at 7 is nonsplit, not split (§1.5). The flagship arithmetic reproduces exactly:
- the 18 + 8 census rows: m_f, A(O), L(1, Sym²f), J and H/12;
- the minimal compensating-zero counts 2/1/2/3;
- the mixed-Raynaud constants D(2)=17 and D(8)=5383;
- the Bolza budgets;
- the signed Fermat floor 7/48;
- K_qual = 22 and K_exact = 28.

Each QUALIFIED verdict names a specific external or inherited input: a Manin constant at 2⁵ ∥ N, Hecke-algebra denominators, inherited W17 thresholds, or long geometric proofs not re-derived here.

## 0. Custody, rules and HEAD drift

[computed] Checks of the pinned inputs:
- The archive TAR `attacks/wave-15r/statements_only.tar` has 346,624 B and SHA-256 `fc095790…94a8`. It is an untracked data file. All 41 `.lean` members are byte-equal to `statements_only/statements_only/*.lean` at the pin.
- The six audited reports have the briefed SHA-256 both at the pin and in the working tree. Their first-add commits are `0d94629`, `8d84bc4`, `39e59bb`, `9816652`, `422b460` and `46f55d9`.
- HEAD moved during the audit, to `9d71548` via `afb9997`, `6c1aa0c` and `ea4c0bc`. Twelve files changed since the pin and none is an audited input.

[read] The post-pin report `6c1aa0c` (`astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md`) raises the diagonal K3 floor bound to c_∞ ≥ 1/4. It also replaces the e_K-dependent stabilization bound with an e_K-independent one. Both are consistent with the pinned statements, and neither is credited here. The post-pin Z5 Part 2 (`9d71548`) builds on the Part 1 component and old-factor bounds without flagging an error in them; it is not audited here.

Rules followed:
- Read-only on tracked files.
- No shell deletion.
- SymPy and numpy only through `uv run --offline`.
- No H1 material read or displayed.
- The privacy scan is run by the verifier itself.

## 1. Key adjudications

### 1.1 The mixed Raynaud bound of `39e59bb` (critical adversarial check): VERIFIED, one nit

[derived] The bound is equation (2) in [`39e59bb` §2](astra_w19_weil_chatelet_torsors_and_open_endpoints.md#L24-L46):

D = (u−1) + N_p e(e−1)·max{1, u e_K v_p(e)}, with N_p = 4, 3, 1 for p = 2, 3, ≥ 5 and u = e for mixed reduction.

Every inequality was audited:
1. **Two cases.** When b < ε′, the retained block needs m ≥ (u−1) + N_p e(e−1). When b = ε′, the logarithmic different (at most v_p(e) in v-units) costs a factor u e_K v_p(e), so the block needs m ≥ (u−1) + N_p u e(e−1)e_K v_p(e). D is the maximum of the two, which is exactly (2).
2. **Kernel length.** The bound 2^t 4^{h−t} covers toric rank t > 0, so mixed toric rank adds no hidden hypothesis. The constants N_p come from 8^h, 9^h, p^h > 4^h.
3. **Elimination lemma.** At most m−1 exceptional rows, with integral multipliers.
4. **Taking u = e** suffices because the needed index k divides e. D is monotone when e is replaced by a multiple.
5. **Edge cases.** For e = 1 or v_p(e) = 0 the reduction is tame, and the report treats it separately with d_0 = 1. There (2) is still a valid, non-sharp upper bound.
6. **Values.** D = 17 at (p, e) = (2, 2) and D = 5383 at (2, 8) were recomputed.

**Nit.** In every wild case u e_K v_p(e) ≥ 1, so the max{1, ·} never selects 1 where (2) is used.

The bound grows with the absolute ramification e_K. That growth is genuine for this proof: the later report `6c1aa0c` exhibits it and supplies a uniform replacement. It is not an error in (2).

[`8d84bc4` §5](astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0.md#L154-L185): the potentially good analogue N_p e(e−1)·max(1, e_K v_p(e)) was re-derived the same way.

### 1.2 The Z5 census, recomputed from the triples: VERIFIED, with a Manin-constant qualification at 2⁵

[computed] For all 18 census rows and all 8 additional triples of [`9816652` §2–3](astra_w19_z5_high_quality_abc_congruence_anatomy.md#L35-L185), my verifier recomputes the following:
- Frey candidates [0, B−A, 0, −AB, 0], minimized by Tate's algorithm, and the conductor from Ogg's formula.
- The isogeny class by Vélu 2- and 3-isogeny search; full rational 2-torsion forces degrees in {1, 2, 3, 4, 6, 8}.
- AGM period areas at 40 digits.
- The unitary L(1, Sym²f) by an approximate functional equation with a θ-relation test.
- The modular degree from the boxed identity m_f A_O = c_f² N L/(2π𝓑) of [§6](astra_w19_z5_high_quality_abc_congruence_anatomy.md#L260-L276).

Results:
- **Printed values.** All agree to every printed digit: quality, R, N, models, degree/class size, A(O), L, J, H(O)/12 and H(F)/12. Agreement means within half a unit in the last place, and to about 5·10⁻¹⁴ relative for L.
- **m_f.** NL/(2πA𝓑) is an integer to better than 10⁻⁸ on every row, including 107520 at N = 3360.
- **Local data at 2 for the three additive controls.** The verifier searches the Sym² conductor exponent f₂ ∈ [2, 8], the local factor at 2 and the root number by the θ relation. It finds f₂ = 6, 6, 4 for N = 3360, 1056, 24, with a trivial local factor and ε = +1. The defect is ≤ 2.3·10⁻¹⁵, against a next best of ≥ 4.6·10⁻³. This confirms 𝓑 = L₂(1) = 1 there.
- **Identity calibration.** The same code gives m = 1, 1, 2, 40 for 11a1, 14a1, 37a1 and 389a1. For 20a1 it needs 𝓑 = 2/3 to reach m = 1, which confirms the local correction in the boxed identity.
- **Optimal models.** For the brief's five rows (4375, 128, 513, 256, 49+576=625) and the 8 additional triples, the modular-symbol periods ∫2πi f dz on closed paths through c = Nk cusps have integral coordinates in every class member's lattice. Exactly one member has index 1: the report's optimal model.
- **Legendre-form area.** On the 15 semistable rows the Frey area equals 16K(x)K(1−x)/c with x = min(a, b)/c, to 10⁻²⁰.

**Qualification.** The analytic route determines m_f/c_f². At N = 3360, 1056 and 24, 2² | N, so Česnavičius's theorem does not give c_f = 1. The printed m_f there therefore relies on c_f = 1, which the report's own homology computation and Cremona's database verification support. The modular-symbol test agrees with c_f = 1 but does not prove it.

**Not recomputed.** The Hecke-algebra denominators r_f, u_F, r_n, the Smith factors and the Brandt factors were not recomputed. All their stated arithmetic relations hold:
- r = u_F r_n;
- s | t and m = s(m/s);
- the Brandt product equals m;
- the printed odd parts match;
- Agashe–Ribet–Stein valuations: r = m at squarefree N and at 24, while r = 2m at 3360 and 1056 with the extra factor at ℓ = 2, where 2² | N.

### 1.3 Artin compensation and the analytic dichotomy of `0d94629`: VERIFIED

[computed] The verifier builds A5, SL(2,5) and S5 from scratch. It computes:
- Burnside–Dixon character tables;
- all subgroups, of which there are 59, 76 and 156;
- every linear character of every subgroup, via kernels K ⊇ H′ with H/K cyclic;
- the induced columns by Frobenius reciprocity.

Results:
- **Columns.** There are 17, 32 and 43 distinct raw columns, of ranks 5, 9 and 7, as in [§6–7](astra_w19_global_e6_faltings_and_nonlinear_artin.md#L188-L249). Full rank means that full monomial Weil positivity forces every irreducible order to vanish at an off-line point.
- **Order vectors.** All four satisfy b(I) ≥ 0 on every column.
- **The constant C.** C, defined as the larger of the maximum absolute row sum of b(χ_i χ̄_j) and the largest |b(I(H,1))|, is exactly 6, 3, 5 and 7. So 2C < 16 < min(e³, √257).
- **Compulsory columns.** These are the [compensation table](astra_w19_global_e6_faltings_and_nonlinear_artin.md#L299-L308) constraints n_{3b} ≥ u and n_4 + n_5 ≥ u; n_{4s} + n_{6s} ≥ u; n_sgn ≥ u and n_6 ≥ u; n_sgn ≥ u, n_{5−} ≥ u and n_{4+} + n_6 ≥ u. Each exists as an actual induced column, with trivial coordinate 0 and disjoint supports.
- **Minima.** The dual bounds equal the primal vectors: 2, 1, 2 and 3 other zeros per unit pole, weighted 7, 4, 7 and 10, giving ratios 7/3, 2, 7/4 and 2.
- **Fusion tails.** M_ρ^d n ≥ 0 entrywise at d = 4 for both A5 triplets and at d = 12 for both spin doublets. The doublets already reach this at d = 6 for 2a and d = 5 for 2b. At odd d ≤ 5 the tested order of 2a^{⊗d} is negative, and for 3a it is negative at d ≤ 3.

[derived] The countermodels:
- **Model (6).** It has D_q reciprocity, local log coefficients 1+ℓ^k+ℓ^{2k} (1 at 2 and 3), simple zeros of the finite Z at 1/3 and 2/3, a simple pole at 1, and an odd centred completion. It has a genuine double target pole at 1/2.
- **Model (7).** The 255 products of the 8 squareclasses are all nonsquare, and |τ| = 16 against the permutation value 256 on Z(H).
- **Spectral model (11).** The p = 449, 659, 997 boxes, the positive Lagrange weights and the three moments all check. The Markov and prime-number-theorem feasibility argument is sound.

These are pseudo-Artin systems. `ARTIN-A5-PAIR` is untouched.

### 1.4 Heights ⇒ Conjecture and K_qual = 22: VERIFIED register, QUALIFIED on one clause

[computed] The canonical gate lists exported by the pinned F13 checker hash to the digests printed in [F13 L146](astra_w19_frontier13_fewifbelow_torsioncm_zilberpink.md#L146-L146): `09ef11b9…` for printed bounds and `dcc0d2ec…` for free bounds. My own fixed-point code then gives:
- **Free bounds.** Exactly 22 singleton mandatory blocks. They are the 22 representatives listed in [`422b460` L260](../wave-18/astra_w18_geometric_core_collapse_and_polyval.md#L260-L262), and they generate all 41 files, so K_qual = 22.
- **Printed bounds.** 27 singletons plus the pair {EffectiveMordell, MordellPlaneCurves}, with the listed 28-element basis, so K_exact = 28.
- **The gate into BLC.** BombieriLangHeights → BombieriLangConjecture is the only free gate into BLC, and deleting it restores 23. No printed-bound gate enters BLC.

[read] Clause by clause against the archive ([BLC L105–L224](../../statements_only/statements_only/BombieriLangConjecture.lean#L105-L224), [BLH L311–L424](../../statements_only/statements_only/BombieriLangHeights.lean#L311-L424)):
- `BombieriLang`, `BombieriLangWith` at free computable constants, and `HyperbolicFinite` are VERIFIED.
- `LangVojtaGenerated` is QUALIFIED. Its proof is long and no gap was found.
- At printed constants the transfer fails, because BLH prints `ack 19 (g + 5)` and `ack 21` while `WithForms` uses `ack 17 (g + 5)`. That is consistent with K_exact = 28.

### 1.5 Erratum: 81+175=256 is not split at 7 (QUALIFIED, conclusion unaffected)

[computed] [`9816652` L194](astra_w19_z5_high_quality_abc_congruence_anatomy.md#L189-L194) states that "all four bad fibres split, with orders 8, 8, 4, 2". The semistable Frey model [1,0,0,−1070,7812] has split I8, I8 and I4 at 2, 3 and 5, but nonsplit I2 at 7. A direct point count mod 7 gives a₇ = −1. This holds for the whole class: the optimal model [1,0,0,210,900] also has a₇ = −1.

The rational Tamagawa number at 7 is still gcd(2, 2) = 2. So the product is 512 > τ(abc²) = 510, and the counterexample to the literal τ(abc²) bound stands.

## 2. Block 1 ledger: `0d94629` (19 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| E1-01 | Literal degree-one identity h^fix_L(E^12) = 12·relFaltingsHeight(E) with Ω₁₂ = ω^{⊠12} ([L74–L86](astra_w19_global_e6_faltings_and_nonlinear_artin.md#L74-L86)) | LS definitions at [L30–L91](../../statements_only/statements_only/LangSilvermanConjecture.lean#L30-L91) located literally; finLogNorm(E,w) = s_w log q_w (base-change conductor); N_L(Ω₁₂,w) = n_w log q_w exactly; archSqNorm(Ω₁₂) = A¹²; bridge H/12 = −½log A − (1/12)log J_E reproduced on all 18 O and 18 F curves | VERIFIED |
| E1-02 | d=6 exceeds the target by ½log q_w iff n_w is odd; d=12k is exact | 12⌈n/2⌉ − 6n ∈ {0, 6}; checked on the four curves | VERIFIED |
| E1-03 | k₆ = ⌈n_w/2⌉, k₁₂ = n_w on every stratum; star tails odd only at j*=3 and at 5, 7; p ≥ 5 drops 2,3,4,6,8,9,10; I_n^* drop 6 | Parsed the pinned tables; Ogg's formula for the 12 ternary orders; Tate on y² = x³+2·5^k and x³+2·5^k x; a 5-twist of 15a1 | VERIFIED |
| E1-04 | Completeness of the 26 dyadic and 12 ternary coefficient classes | 24 finite labels + 2 star families counted; the dyadic class → n_w assignment is inherited from W17 | QUALIFIED |
| E1-05 | x³−x, x³−2x, x³−6x, x³−150x+375: J_E = 64, 512, 13824, 6750000 (c₁₂ = 1/J_E); zero drop at good and multiplicative primes | Tate data: III; III; III, III; II, II, I0*, I1; J_E = gcd(\|Δ\|, \|c₄\|³); N = 32, 256, 2304, 248400 | VERIFIED |
| E1-06 | d₁ = 6, 8, 8, 12 | D = 2, 4, 4, 12 recomputed and D⌈H/D⌉ evaluated; H relies on inherited covers (defects at d = 2…5 for E₁; fourfold cost 49/16 > 3 for E₀) | QUALIFIED |
| E1-07 | Global gluing over ℚ with the archive's quantifier order | Single scalar c₁₂ = Πp^{−n_p}; clopen tests and a finite list; no good-prime charge | VERIFIED |
| E1-08 | No single scalar over ℚ(√−5) for j = (1+√−5)/2 | Ramified prime over 2 nonprincipal (a²+5b²=2 unsolvable) | VERIFIED |
| E1-09 | archSqNorm(Ω_d) = archSqNorm(ω)^d; the Tate-curve mass is y | Tonelli on the sheet sum; area of ℂ/(ℤ+τℤ) | VERIFIED |
| E1-10 | Full monomial Weil positivity forces every off-line irreducible order to vanish | Induced columns have full rank 5/9/7; the Laplace-transform argument of [§7](astra_w19_global_e6_faltings_and_nonlinear_artin.md#L238-L249) checked | VERIFIED |
| E1-11 | 17/32/43 distinct raw columns; the four order vectors pass every b(I) ≥ 0 test | Subgroups 59/76/156, all linear characters | VERIFIED |
| E1-12 | Bounds C = 6, 3, 5, 7 | Maximum of the row-sum bound and the permutation inductions | VERIFIED |
| E1-13 | Minimal compensating zeros 2 (A5 3a, ratio 7/3), 1 (SL₂(5) 2a, ratio 2), 2 (S5 4−, 7/4), 3 (S5 5+, 2) | Compulsory columns with disjoint supports and trivial coordinate 0 = dual certificates; primal vectors attain them | VERIFIED |
| E1-14 | Fusion tails from d = 4 (A5 triplets) and d = 12 (spin doublets) | Exact integer M_ρ^d n ≥ 0; nonnegative already from d = 6 (2a) and 5 (2b) | VERIFIED |
| E1-15 | Synthetic Euler-product model (6) with a real double pole at 1/2 | Reciprocity, log coefficients, zeros at 1/3 and 2/3, pole at 1, odd centred factor, √257 > 16 > 2C | VERIFIED |
| E1-16 | Real pole at any β ≠ 1/2 via fresh primes | Positivity from p^{m−1−m·max(β,1−β)} > 2C; grid cancellations | VERIFIED |
| E1-17 | Model (7) with ζ_K over D₄⁴ and a shifted Hecke zero | 255 nonsquare products; \|τ\| ≤ A/16; a − 2\|b\|/16 ≥ 0 since C ≤ 7 | VERIFIED |
| E1-18 | Spectral model (9)–(12): isolated critical-line pole pair with positive Landau and Weil sides | Boxes (.10,.12), (.48,.51), (.90,.91); weights 0.260, 0.477, 0.263; three moments symbolic; Markov + PNT feasibility | VERIFIED |
| E1-19 | Finite full divisor ⇒ constant (Hadamard) | e^{Q}R with exponentially small log-derivative forces Q′ = 0, R′/R = 0 | VERIFIED |

## 3. Block 2 ledger: `8d84bc4` + `39e59bb` (18 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| T2-01 | T^d ≅ T × E^{d−1} for a torsor T | (x, y) ↦ (x, y − x), iterated | VERIFIED |
| T2-02 | Exact floor c_∞(T) = α_L(T) − s(A), attained at a finite power ([`39e59bb` §1](astra_w19_weil_chatelet_torsors_and_open_endpoints.md#L7-L22)) | Consistent with all five benchmarks below; the attainment step uses the pooled-elimination machinery, not re-derived | QUALIFIED |
| T2-03 | Wild supersingular torsor floor 1/3 | Point (−π⁻², −½) on Y²+Y = X³ with π³ = −2; X³ = −1/4 = Y²+Y | VERIFIED |
| T2-04 | x³+3y³+9z³ = 0 over ℚ₃: floor 5/36 | 17/9 − 7/4 = 5/36; u³/3 = 1−u+u² for u = 1+∛2; s = 7/4 from the unit linear coefficient | VERIFIED |
| T2-05 | Prime-to-p and split Tate torsors have floor 0 | Tame trivialization; the Tate parametrization splits the torsor | VERIFIED |
| T2-06 | y² = −x⁴−1 has floor 0 | max_b min(1−b, b−1/4) = 3/8; Jacobian Y² = X³−4X has v(Δ) = 12 | VERIFIED |
| T2-07 | Km(E₁×E₁): s = α₁ = 5/4, d₀ = 1 ([`8d84bc4` §3](astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0.md#L59-L100)) | Read; not re-derived | QUALIFIED |
| T2-08 | Diagonal K3 X₄: s = 11/8 from the integral model (6) | Over ℤ[π]/(π⁸−2): F/4 and Q integral, division by J − λZ leaves a remainder divisible by λ², reductions give both equations of (6); dx dy dz = ρ⁴dA dB dS; s = v(2)+v(λ) | VERIFIED |
| T2-09 | α₁(X₄) = 7/4 ([`8d84bc4` L129–L152](astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0.md#L129-L152)) | Read; the chart determinant 2 − 1 − 1/4 + 1/2 = 5/4 checks; the full minimization is not re-derived | QUALIFIED |
| T2-10 | c_∞(X₄) ≥ 1/8 > 0 ([`39e59bb` L128–L168](astra_w19_weil_chatelet_torsors_and_open_endpoints.md#L128-L168)) | Derivation-gain structure checked (coefficient value 7/8, product-rule term 14/8); graded orthogonality of the 4^d basis not re-derived; post-pin Astra claims ≥ 1/4 | QUALIFIED |
| T2-11 | Signed Fermat X⁴+Y⁴ = Z⁴: exact coordinate floor 7/48 ([L170–L233](astra_w19_weil_chatelet_torsors_and_open_endpoints.md#L170-L232)) | Upper breaks (1,2), (1,3); differents 8, 10; C = B/3 = 7/48, 1/2 − C = 17/48; max(B−l, 0, 3l/2−1/2) ≤ C on [7/24, 17/48]; ∂-gains C | VERIFIED |
| T2-12 | All-plus Fermat curve: zero floor for every rational canonical form | Read; not re-derived | QUALIFIED |
| T2-13 | Bolza Jacobian α₁ = 29/16 via the 37/16 budgets ([L234–L321](astra_w19_weil_chatelet_torsors_and_open_endpoints.md#L234-L320)) | Each budget checked under its hypothesis: 9/4+h−m, 9/4+m−h+1/8, 4−7/8−15/16+1/8, 33/8−2h₁, 13/4−h, 1+min(5/4+a, 3/2−a)−a/2 (maximum exactly 37/16), 5/2−h/2, 15/16+11/8, 1+1/16+5/4 | VERIFIED |
| T2-14 | Bolza α₂ = 51/16, α₃ = 73/16, α₄ = 6, d₀ = 4 | Sequence 3d/2 + max(0, (7−2d)/16) checked; the lower bounds for α₂, α₃ are not re-derived | QUALIFIED |
| T2-15 | Mixed Raynaud bound (2) | §1.1 | VERIFIED |
| T2-16 | Potentially good bound N_p e(e−1)·max(1, e_K v_p(e)) | Re-derived as in §1.1 | VERIFIED |
| T2-17 | Elimination lemma: integral multipliers, at most m−1 exceptional rows | Re-derived | VERIFIED |
| T2-18 | Selmer cubic 3x³+4y³+5z³ has local points at 2, 3, 5 | (1,0,1) mod 2; F(0,7,1) = 1377 = 3⁴·17 with ∂_y value 588 (v₃ = 1, Hensel); (3,1,0) mod 5 | VERIFIED |

## 4. Block 3 ledger: `9816652` (21 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| Z5-01 | Quality, R, N and the minimal Frey model on all 18 rows | Recomputed from the triples; exactly one sign twist matches | VERIFIED |
| Z5-02 | Optimal model, F→O degree and class size | Vélu search; degrees in {1, 2, 3, 4, 6, 8} | VERIFIED |
| Z5-03 | A(O), J(O), H(O)/12, H(F)/12 (the E^12 bridge) | AGM at 40 digits; J = gcd(\|Δ\|, \|c₄\|³); every printed digit | VERIFIED |
| Z5-04 | L(1, Sym²f) | AFE with θ-defect ≤ 4.6·10⁻¹⁵; f₂ = 6, 6, 4 and 𝓑 = 1 found by θ search | VERIFIED |
| Z5-05 | m_f on the 15 semistable rows | NL/(2πA) integral to 10⁻⁸; c_f = 1 by Česnavičius (p² ∤ N) | VERIFIED |
| Z5-06 | m_f = 107520, 1920, 1 at N = 3360, 1056, 24 | m_f/c_f² recomputed exactly; c_f = 1 at 2² \| N is external | QUALIFIED |
| Z5-07 | r_f = 215040 and the Fourier/homology/Brandt splits | All stated arithmetic relations and ARS valuations hold; the denominators themselves are not recomputed | QUALIFIED |
| Z5-08 | Genus and new dimension (737/48 at 3360, …) | Genus formula and the β-convolution, all 18 rows | VERIFIED |
| Z5-09 | Optimality identification | Modular-symbol lattice: unique index-1 member = O on five brief rows and 8 additional rows | VERIFIED |
| Z5-10 | Additional triples table (8 rows) | Quality, A(O), L, m_f, primary split, F old × new = m | VERIFIED |
| Z5-11 | Multiplier 8 at 81+544=625 (N = 510); 2 → 8 at 32+49=81 | Degree 8, split I2 → I16 at 2; degree 4, split I2 → I8 | VERIFIED |
| Z5-12 | d ≤ 8 under full 2-torsion; Πc_p(O) ≤ 8^{ω(N)}Πn_p(F) and c^{geom}_{2,O} ≤ 8n₂ ≤ 16 log₂ c | Mazur–Kenku set gives {1,2,3,4,6,8}; numerators of n_p(O)/n_p(F) divide d | VERIFIED |
| Z5-13 | 3+125=128: rational Tamagawa product 8, geometric 72 | Tate on [1,0,1,−334,−2368] | VERIFIED |
| Z5-14 | 81+175=256: all four bad fibres split, orders 8,8,4,2, product 512 > τ(abc²) = 510 | Orders and product correct; the fibre at 7 is nonsplit (§1.5) | QUALIFIED |
| Z5-15 | A_F = 16K(x)K(1−x)/c and Y/3 ≤ K(1−x) ≤ 3Y, π/2 ≤ K(x) ≤ π/√2 ([L229–L248](astra_w19_z5_high_quality_abc_congruence_anatomy.md#L229-L248)) | 15 semistable rows to 10⁻²⁰; log-spaced grid to x = 10^{−29.9} | VERIFIED |
| Z5-16 | comp = c^{o(1)} and u_old = c^{o(1)} | Πn_p ≤ τ((abc)²); 8^{ω(N)}, 96^{\|P\|} = N^{o(1)} | VERIFIED |
| Z5-17 | u_old ≪_ε N^{8/3+ε} | Pastén's exponent is cited, not re-proved | QUALIFIED |
| Z5-18 | c ≥ N^{1+δ} ⇒ r_new ≥ N^{2+δ−o(1)} | m_f = NL/(2πA_O) with A_O ≤ d·A_F ≪ c^{−1+o(1)}, Watkins's L(1) ≥ 0.033/log Q; constants 0.033√2/(768π²), 768 = 2·8·48 | VERIFIED |
| Z5-19 | Multi-prime gluing and the Eisenstein prime ℓ = 2 | valuations of the S_p factors add over P; trace losses s_ℓ = 0/1/5; finite-flat Kummer test | VERIFIED |
| Z5-20 | Partner orbits D/i and the level-35 partner at 32+343=375 | Not recomputed (needs newforms at all D \| N) | QUALIFIED |
| Z5-21 | Boxed identity with 𝓑 = Π_{p²\|N}L_p(1) | Calibrated on 11a1, 14a1, 37a1, 389a1, 30a1 and 20a1 (𝓑 = 2/3) | VERIFIED |

## 5. Block 4 ledger: `422b460` + `46f55d9` (12 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| BL-01 | Heights ⇒ `BombieriLang` (L105–L108) | [`422b460` §1, §2](../wave-18/astra_w18_geometric_core_collapse_and_polyval.md#L9-L99); Vojta with D = 0, Northcott | VERIFIED |
| BL-02 | Heights ⇒ `BombieriLangWith` at free computable constants | Primitive θ presentation; the V.M + m ≤ g budget | VERIFIED |
| BL-03 | Heights ⇒ `HyperbolicFinite` | Finite homogeneous presentation; `HyperbolicAlgorithm` search bound | VERIFIED |
| BL-04 | Heights ⇒ `LangVojtaGenerated` | Long proof (log forms, bounded order, special loci); no gap found, not every step re-derived | QUALIFIED |
| BL-05 | BombieriLangHeights ⇒ BombieriLangConjecture (free constants) | Conjunction of BL-01 to BL-04 | QUALIFIED |
| BL-06 | No transfer at printed constants | `ack 19 (g + 5)`, `ack 21` in BLH vs `ack 17 (g + 5)` in `WithForms`; no printed gate into BLC | VERIFIED |
| BL-07 | K_qual = 22 and K_exact = 28 | Digests reproduced; independent closure: 22 singleton blocks; 27 + 1 pair; both bases generate; premise-incidence SCC counts 37 and 40 | VERIFIED |
| BL-08 | The drop 23 → 22 is exactly the BLH → BLC gate | Deleting it gives 23 | VERIFIED |
| BL-09 | Vojta ⇒ SectorPacking, degree clause | Integer points of the sector of opening arctan α are {y ≤ αx}; `DegreeTwo` applies | VERIFIED |
| BL-10 | SectorPacking, ¬Irrational α clause | Relies on cited packing literature | QUALIFIED |
| BL-11 | FewIfBelow sextic obstruction ([F13 §1](astra_w19_frontier13_fewifbelow_torsioncm_zilberpink.md#L16-L43)) | F = (x³−y²)²+x² gives F(s², s³) = s⁴ = R^{4/3}; x⁶+x³y²+y⁴ = (x³+y²/2)²+3y⁴/4 | VERIFIED |
| BL-12 | Pell automorph, (2+√3)⁶ = 1351+780√3 preserving a mod 10, irreducibility of y²+x⁶+x+1, (1+1/d_{k−1})/d_k ≤ 3/4 | SymPy | VERIFIED |

## 6. Gate C strength ledger (six anchors)

[derived] The anchors and benchmarks are those of the pinned ledger ([Gate C anchors](../../STRENGTH_LEDGER.md#L16-L21)). No anchor is proved.

| Universal anchor | Benchmark | What the audited results establish | Audit status |
|---|---|---|---|
| **`ANCHOR-ABC`** | `ABC-QUAL-FREY` | Z5 localization: any power-saving abc failure (c ≥ N^{1+δ}) must appear in the newform congruence denominator r_new ≥ N^{2+δ−o(1)}; the component and old factors are c^{o(1)} | Conditional localization VERIFIED; no arrow to the benchmark |
| **`ANCHOR-AXD`** | `AXD-DYADIC` | Exact m_f, u_F, r_n census on the Frey family; the dyadic old factor is bounded but the benchmark inequality is untouched | Census VERIFIED; no credit |
| **`ANCHOR-ERH`** | `ERH-F12-SIZE` | Full monomial Weil positivity ⇒ off-line orders vanish (rank argument) | Implication VERIFIED; benchmark untouched |
| **`ANCHOR-ARTIN`** | `ARTIN-A5-PAIR` | Compensation minima 2/1/2/3; pseudo-Artin countermodels show zero-spectrum tests cannot force holomorphy | VERIFIED as obstructions; no pair holomorphy |
| **`ANCHOR-DED`** | `DED-A5-RHO4` | None | Untouched |
| **`ANCHOR-GEOM`** | `GEOM-INTERFACE` | Literal degree-one identity at twelve, gluing, the ℚ(√−5) obstruction; torsor floors and stabilization bounds; archive-internal BLH ⇒ BLC (K_qual 22) | Interface identities VERIFIED; no HeightConjecture, Lang–Silverman or Zilber–Pink statement proved |

## 7. List A: uncertainties and follow-up spot-checks

1. **Manin constant at 2⁵ ∥ 3360, 2⁵ ∥ 1056, 2³ ∥ 24.** The analytic identity fixes m_f/c_f². The printed m_f needs c_f = 1 there (Z5-06).
2. **Hecke denominators.** r_f = 215040, u_F, r_n, the Smith factors (s, t) and the Brandt factors were not recomputed. That needs the integral Hecke algebra in genus 737 (Z5-07).
3. **Erratum.** 81+175=256 is nonsplit at 7; only the wording of r4 L194 is wrong (Z5-14).
4. **Not recomputed: partner orbits.** The D/i orbits, trace strings and the level-35 reducible partner at 32+343=375 (Z5-20).
5. **Inherited from W17.** The dyadic class → n_w assignments and the thresholds h_w behind d₁ = 6, 8 (E1-04, E1-06).
6. **K3 floors.** α₁(X₄) = 7/4 and c_∞(X₄) ≥ 1/8 depend on graded orthogonality arguments not re-derived here. The post-pin `6c1aa0c` asserts c_∞ ≥ 1/4 (T2-09, T2-10).
7. **Read, not re-derived.** The Kummer α_d = 5d/4, the zero floor of the all-plus Fermat curve, the lower bounds behind Bolza α₂, α₃, and the general attainment of c_∞ = α − s (T2-02, T2-07, T2-12, T2-14).
8. **Mixed Raynaud.** max{1, ·} is redundant in every wild case. The e_K growth is real for this proof (§1.1).
9. **Cited inputs.** `LangVojtaGenerated` (long proof), SectorPacking's irrationality clause, Pastén's 8/3 exponent and Watkins's constant 0.033 are cited (BL-04, BL-10, Z5-17).
10. **Spin doublets.** The stated fusion threshold 12 is safe but not sharp: whole-vector nonnegativity holds from d = 6 (E1-14).

## 8. List B: high-impact load-bearing claims certified by the second family

1. **The Z5 census, all 18 + 8 rows.** Recomputed from the triples: Frey and optimal models, degrees, A(O), L(1, Sym²f), J, H/12 and m_f = NL/(2πA𝓑). Optimality is identified by modular symbols, and 𝓑 = 1 by θ search (Z5-01 to Z5-05, Z5-08 to Z5-11, Z5-21).
2. **The E^12 bridge.** h^fix(E^12)/12 = −½ log A − (1/12) log J_E against the literal LS definitions, with d=6 rounding exactly at odd n_w (E1-01, E1-02, Z5-03).
3. **Artin compensation.** Minimal compensating zeros 2/1/2/3 with ratios 7/3, 2, 7/4, 2. Ranks 5/9/7 kill off-line orders under full monomial Weil positivity. C = 6/3/5/7. The synthetic pole model (6) checks (E1-10 to E1-15).
4. **Torsors, Fermat and Bolza.** Signed Fermat floor 7/48, wild cubic 5/36, Bolza 29/16 budgets, and the X₄ integral model (T2-03 to T2-06, T2-08, T2-11, T2-13).
5. **Mixed Raynaud stabilization bound.** Every inequality re-derived, with D(2) = 17 and D(8) = 5383 (T2-15 to T2-17).
6. **The register.** K_qual = 22 and K_exact = 28, recomputed. BLH → BLC is the unique free gate into BLC, and deleting it restores 23 (BL-07, BL-08).
7. **Component multiplier 8 at N = 510.** Split I2 → I16 at 2 under a degree-8 optimal isogeny (Z5-11).

## 9. Verifier stages

[computed] Timings come from the run that generated this report. Total 6.2 s including the selftest; `--selftest` adds 19 mutation controls, all rejected.

| Stage | Measured (s) | Checks | Code |
|---|---:|---|---|
| `custody` | 0.58 | TAR size and SHA-256; six report SHA-256 at the pin and in the tree; first-add commits; 41 members byte-equal to the pinned archive tree; no audited input changed after the pin | [L787–L808](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L787-L808) |
| `anchors` | 0.00 | LS, BLC, BLH and PolynomialValues definition lines; `ack 17/19/21` levels | [L822–L833](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L822-L833) |
| `block1_curves` | 0.00 | Tate data, conductors, J_E, D, d₁, sixfold rounding for the four curves | [L847–L874](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L847-L874) |
| `block1_strata` | 0.00 | Pinned dyadic and ternary tables; star tails; p ≥ 5 drops; I_n^* drop; ℚ(√−5) | [L877–L908](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L877-L908) |
| `block1_artin` | 0.44 | A5, SL(2,5), S5 from scratch; subgroups, linear characters, induced columns, ranks, b(I) ≥ 0, C, compulsory columns, primal = dual, fusion tails | [L920–L969](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L920-L969) |
| `block1_models` | 0.21 | Model (6) reciprocity and log coefficients; model (11) boxes, weights, moments; D₄⁴ squareclasses | [L972–L1016](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L972-L1016) |
| `block2` | 0.03 | Raynaud D values and edge cases; Bolza sequence and budgets; signed Fermat breaks, differents and excess; wild cubic; quartic; Selmer points; torsor point | [L1022–L1087](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L1022-L1087) |
| `block2_x4` | 0.17 | X₄ integral model over ℤ[π]/(π⁸−2): integrality, division by J − λZ, both special equations | [L1090–L1154](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L1090-L1154) |
| `block3` | 4.76 | 18 + 8 census rows from the triples; θ search at 2; modular-symbol optimality; genus and new dimension; Tamagawa and multiplier checks; Legendre areas and K bounds | [L1160–L1449](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L1160-L1449) |
| `block4` | 0.01 | Gate digests; closure; mandatory blocks; bases; SCC counts; sensitivity; polynomial identities | [L1466–L1544](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L1466-L1544) |
| `privacy` | 0.00 | Privacy patterns in the verifier and report | [L1553–L1561](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L1553-L1561) |
| `ledger` | 0.00 | Ledger tallies equal the header table; the report quotes this file's SHA-256 | [L1564–L1584](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L1564-L1584) |
| `selftest` | 0.03 | 19 mutation controls | [L1587–L1634](../checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py#L1587-L1634) |

## 10. Reproduction and deliverables

[read] From the repository root:

```
uv run --offline --with sympy --with numpy python3 -B attacks/checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py --selftest
```

Add `--details` for per-row values and the θ-search table. Verifier SHA-256: `388b51296462d69a438ef4eb9d77e77730f5f363d1f00120f6d8ed725dba9da5`.
