# Opus 5.5 cross-family audit of the five Wave 19 Astra results after 04bcf62: e_K-free stabilization and the 229 bound, Z5 Part 2, K_qual 21, Cluster-7 sum–product, and self-square Artin orders

Pinned at `cc78e1d699971d27f7dd31539462ffdea87bb200`. This is the second-family (Opus 5.5) Dual-List audit of the five Astra commits that the flagship audit [`04bcf62`](opus55_audit_w19_flagship_e12_torsors_z5_kqual22.md) did not cover. All five landed after that audit's pin `7cf4cd5`. Every recomputable number was recomputed with code written for this audit, and no Astra checker code was imported or run. No `lake`, `lean`, `leanchecker` or `.lake` access was used. The W19-6P3 response file was not opened.

| Block | Scope | Claims | VERIFIED | QUALIFIED | REFUTED |
|---|---|---:|---:|---:|---:|
| 1 | e_K-free abelian stabilization, 229 and 720 ([`6c1aa0c`](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md), [`cc78e1d`](astra_w19_blind_twin_w19_6p3_benchmark.md) Part III, [`6ac485a`](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md) §4–§6) | 29 | 18 | 11 | 0 |
| 2 | Z5 Part 2 census and adjoint Selmer ([`9d71548`](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md), [`cc78e1d`](astra_w19_blind_twin_w19_6p3_benchmark.md) Part II) | 20 | 11 | 9 | 0 |
| 3 | K_qual 22 → 21 and Frontier 14 ([`9cd024e`](astra_w19_frontier14_cluster1_satellites_and_uf.md)) | 16 | 8 | 8 | 0 |
| 4 | Cluster-7 sum–product geometry ([`6ac485a`](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md) §1–§3) | 12 | 7 | 5 | 0 |
| 5 | Self-square Artin orders at a zeta zero ([`cc78e1d`](astra_w19_blind_twin_w19_6p3_benchmark.md) Part I) | 11 | 9 | 2 | 0 |
| **Total** | | **88** | **53** | **35** | **0** |

**Verdict.** There are no refutations, and every recomputable number matches. Highlights:
- **No e_K leak.** The relative-Frobenius and cyclic-descent proof of `6c1aa0c` has none (§1.1). Every constant is measured in absolute units, and the saving and the interpolation loss scale with the same separation depth, so e_K cancels.
- **The 229 surface bound of `cc78e1d`.** An exhaustive search over all 256 subgroups of the dyadic Sylow group W ⊂ Sp₄(𝔽₁₁) gives exactly 229 (§1.2).
- **The Z5 census of `9d71548`.** It reproduces exactly from an independent radical-pair sieve: 13/117/252/86 triples and the four maxima. PARI/GP confirms the minimal modular degree on all 31 Frey classes, including m = 1,579,253,760 at N = 53,130 (§1.3).
- **K_qual falls from 22 to 21.** This holds in the register once the new free gate Vojta ⇒ EffectiveFaltingsCosets is granted. I checked every free clause of the coset file against the literal Vojta statement and found no gap. The gate itself rests on a long paper proof (§1.4).
- **Block 4 Gate C note.** The UniformMordell exponents 11/10 and 6/5 lie strictly below the unconditional 5/4 (Elekes) and 1519/1139 (Basit–Lund). They transfer no strength to `ErdosSzemeredi` (§1.5).
- **The self-square Artin obstruction.** It holds at every base-zero multiplicity m ≥ 1, with sharp counts 2 (A₅, 3a) and 1 (SL₂(5), 2a). The count becomes 2 for SL₂(5) once formal symmetric powers are added (§1.6).

There is one wording erratum (nit). It is in [`9cd024e` L155](astra_w19_frontier14_cluster1_satellites_and_uf.md#L155-L155): "the infimum … exceeds it by 1/6" is true only for ℓ ≥ 3. The archive's `ClassGroupTorsionWith` also admits ℓ = 2, where (d, ℓ) = (2, 2) gives 1/4, an excess of 1/12. The conclusion is unaffected.

Each QUALIFIED verdict names the input that this audit did not re-derive. These are:
- long geometric proofs that were read but not re-derived;
- cited theorems: Liu, DFG/DDT, Stewart–Yu, Basit–Lund, Ellenberg–Venkatesh;
- Hecke-algebra denominators that were not recomputed;
- profiles inherited from W17.

## 0. Custody, rules and HEAD drift

[computed] Checks of the pinned inputs:
- **Archive TAR.** `attacks/wave-15r/statements_only.tar` has 346,624 B and SHA-256 `fc095790…94a8`. It is an untracked data file. All 41 `.lean` members are byte-equal to `statements_only/statements_only/*.lean` at the pin.
- **The five reports.** Each has the briefed SHA-256 at the pin and in the working tree. Their first-add commits are `6c1aa0c`, `9d71548`, `9cd024e`, `6ac485a` and `cc78e1d`.
- **Order of the commits.** `git rev-list 7cf4cd5..cc78e1d` is `afb9997`, `6c1aa0c`, `ea4c0bc`, `9d71548`, `04bcf62`, `d2579b5`, `9cd024e`, `6ac485a`, `cc78e1d`. So two of the five audited commits precede the flagship audit commit `04bcf62` itself, though not its pin.
- **HEAD drift.** HEAD moved during this audit to `030196b`, 13 commits past the pin, with 47 files changed. None of them is an audited input.

[read] The post-pin commits are consistent with this audit:
- **Fable W19-6P2 audit, `a02aeb2`.** It refutes a stronger sum–product significance claim of a different benchmark (B30) by the same Elekes comparison. It also notes, independently, that 6/5 lies below 5/4 ([Fable L131–L136](fable_audit_w19_6p2_four_chasms.md#L131-L136)).
- **Frontier 15, `9e966fe`.** It prints the same register, 48/37/21 free and 17/40/28 printed, with the same digests ([F15 L198–L203](astra_w19_frontier15_mordell_langsilverman_and_d2.md#L198-L203)). Its order-64/128 surfaces leave 720 ∣ M(2) ∣ 2880 undecided.
- **W20 prompt `42a1d46`.** It uses m_f = 1,579,253,760 at N = 53,130, the value confirmed here by PARI. Its "exact-cap SF refutation" concerns a W20 conjecture, not a claim of `9d71548`.
- **Fable W20 council memo #4, `84a18fd`.** It quotes the same open ranges as this audit: Jac(C₃) in [4, 16], X₄ in [1/4, 3/8], the surface d₀ in [6, 229], D(2) in {720, 1440, 2880}, and K_qual 21 ([memo L23–L24](../wave-20/fable_w20_strategic_deliberation.md#L23-L24)).
- **W20 Artin joint-zero report, `030196b`.** It treats self-square order positivity as an extra hypothesis, which rules out triplet poles only away from the base zeros ([L295](../wave-20/astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L295-L295)). This matches B5-07 and B5-09: at m = 0 the test forces nonnegative orders, and at every m ≥ 1 poles survive it.

Rules followed:
- Read-only on tracked files.
- No shell deletion.
- SymPy and numpy only through `uv run --offline`.
- PARI/GP 2.17.4 used only for the optional `--gp` cross-check.
- The verifier itself runs the privacy scan.

## 1. Key adjudications

### 1.1 e_K never enters the relative-Frobenius bound (critical check): VERIFIED, inherited chart QUALIFIED

[derived] The theorem is H(e, p, u) = uP_p − 1 + F_p e(e−1), with (P_p, F_p) = (4, 16), (3, 6), (1, 1). Its cyclic refinement is d ≥ uP_p − 1 + Σ_{σ≠1} F_σ ([`6c1aa0c` §2](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L22-L26), [cuts](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L70-L76)). I re-derived each place where absolute ramification could enter:
1. **Depth.** t_σ = w((σπ_L − π_L)/π_L) ≤ w(p)/(p−1) ([L28](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L28-L28)). If t_σ were larger, then in (1+D)^k − 1 applied to π_L the j = 1 term would be strictly smallest. Here k = ord σ and D = σ − 1. This follows from v_p C(k, j) ≥ v_p(k) − v_p(j), from (j−1)/(p−1) ≥ v_p(j), and from w(D^j π_L) ≥ w(π_L) + j t_σ, which comes from the uniformizer-basis expansion. The bound is the classical i_G(σ) − 1 ≤ e_L/(p−1), written in w(p) = 1 units.
2. **Cut ring.** b_σ ≤ t_σ ≤ w(p)/(p−1) ≤ w(p), because the uniformizer is one of the tests. So 𝒪/I_b has characteristic p for every e_K, including cuts below the value of the uniformizer.
3. **Root map.** q-th roots are taken only on constants, by Teichmüller digits over the finite (hence perfect) residue field of the constants ([L38](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L38-L38)). Binomial errors have value ≥ w(p) ≥ B. Residue fields of the function field are never root-extracted. The Frobenius factorization is applied to a smooth group scheme over the truncated constant ring, which needs no perfectness, so imperfect residue fields at function-field valuations cause no problem.
4. **Coefficient extension.** M′ = M(π_M^{1/P_p}) has degree uP_p over L. Tame and unramified enlargements are free in the original units, and μ_p is adjoined tamely.
5. **One cyclic layer.** The descent cost is w(p) − (p−1)t = (p−1)γ(u) ≤ (p−1)b ([L194](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L194-L194)). This is exact Kummer arithmetic: σθ − θ = (ζ_p − 1)θ, with w(ζ_p − 1) = w(p)/(p−1).
6. **Cancellation.** Every stage saves at least b/F_σ, and the orbit interpolation loses at most e(e−1)b_* once ([L40](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L40-L40)). Both are linear in the same depth b_*, so the old ratio N_p u e e_K v_p(e) is replaced by a pure group count.

Results:
- **Old cap.** Its growth was confirmed: the savings 1/16, …, 1/128 in the ℚ₂(2^{1/n}) tower are exactly 1/(8n) ([L18](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L18-L18)).
- **Thickening.** deg(1 − a) ≤ 4^h holds for every cyclotomic eigenvalue pattern of dimension ≤ 2, with equality only at −1. Hence p^j ≤ 4.
- **Optimized cuts.** The cuts B_j = b Σ_{t≥j} p^t / F_σ save b/F_σ at every stage.
- **Binomial lemma.** Checked for p ≤ 7 and k < 400.

The proof still uses three inherited ingredients:
- the pinned Raynaud chart of `39e59bb`, whose inequalities the flagship audit re-derived;
- the W17 simultaneous approximation;
- the full-wedge interpolation of `8d84bc4`.

These were read, not re-derived. Hence B1-06 is QUALIFIED while B1-01 to B1-05 are VERIFIED.

### 1.2 The 229 bound for all abelian surfaces: VERIFIED by exhaustive search

[computed] The verifier builds W = (Q₈ × Q₈) ⋊ C₂ inside Sp₄(𝔽₁₁). Here 11 ≡ 3 mod 8, and the 2-part of |Sp₄(𝔽₁₁)| is 2⁷. The structure of W:
- **Element orders.** 1, 11, 68 and 48 elements of orders 1, 2, 4 and 8. There are 3 base involutions and 8 swaps.
- **Characteristic polynomials.** All 48 elements of order 8 have characteristic polynomial Φ₈. Since Φ₈(1) = 2, H₁ cannot contain them.
- **Squares.** 36 base elements square to −I.
- **Subgroups.** There are 256. By order, those containing −I number [0, 1, 27, 79, 79, 31, 7, 1] and those omitting it [1, 10, 12, 8, 0, 0, 0, 0]. This is exactly the census of [`6ac485a` §4](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L142-L147).
- **Index-two subgroups.** All 7 contain ΔQ₈ and (−1, 1), and only the base avoids order 8.

Then, for every H ≤ W, the search runs over:
- every normal H₁ ⊴ H without elements of order 8;
- every normal elementary abelian H₂ ⊆ H₁ of order ≤ 4.

It evaluates 3 + Σ F_σ with F_σ = 1 + 2·1_{H₁} + 4·1_{H₂}, applying both printed improvements: F ≤ 2 for σ² = −I in H₁, and F_{−I} ≤ 4 ([`cc78e1d` L149–L171](astra_w19_blind_twin_w19_6p3_benchmark.md#L149-L171)). The maximum is **exactly 229**. The case maxima are 165, 181, 221 and 229, each within the printed 204/204/224/229.

The search relaxes one printed constraint: a rank-two H₂ need not contain −I. It is therefore a superset of the admissible configurations, and the bound holds a fortiori. The two improved savings are deformation arguments, read and not re-derived (B1-12).

### 1.3 Z5 Part 2: census re-enumerated, record class confirmed; Selmer identification QUALIFIED

[computed] Census and record checks:
- **The search box.** c ≤ 10⁹, N ≤ 10⁵, c ≥ N, 32 ∣ abc, 3 ≤ ω ≤ 6. An independent radical-pair sieve gives 13, 117, 252 and 86 triples. The maxima are 3+125, 343+59049, 121+255879 and 121+48234375, as printed ([`9d71548` §1](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L11-L24)).
- **All 25 + 6 rows.** My own Tate algorithm gives minimal discriminant 2-exponent 2k − 8 for each row. So k = 4 is good at 2 (N = R/2), and k ≥ 5 forces N = R; this is the 32 ∣ abc selection. The controls 1+80 (N = 15) and 16+16807 (N = 117761) behave as stated.
- **PARI/GP.** `ellisomat` with the minimum of `ellmoddegree` over each class reproduces m for all 31 rows. This includes 1,579,253,760 = 68·1152·20160 at N = 53,130 and 49,500 at N = 2,534.
- **The record class.** It has four curves, no 3-isogeny, and the Frey and optimal n_p vectors (34, 4, 12, 6, 4, 2) and (68, 2, 6, 3, 2, 4).
- **Record Selmer arithmetic.** The 7-unit test is a non-cube, so C₇,₃ = 3. At NP = 1,859,550 the relaxed order is 729, and S₃ = 729/(9·9) = 9. Also S₅ = 5, S₇ = 7, S₁₇ = 1.
- **Other tables.** The 18 Selmer rows, the 11 new dimensions and the 9 matched comparisons all reproduce. The matched-change tallies are 6/2/1 for v₂, 4/3/2 for the odd part and 7/2/0 for the new order. The N = 39,270 reversal holds: r_new is 1792 at q = 1.37156 (k = 7) against 2080 at q = 1.29525 (k = 15), and all three c are odd.

[derived] The genus-four test family has these properties:
- the Legendre 3-line cover has monodromy PSL₂(𝔽₃) of order 12 and base genus 0;
- its λ = s⁵ pullback has seven 3-cycle branch points, so 2g − 2 = −8 + 14 and g = 4;
- the fifth-power transform loses exactly δ/(5 + 4δ).

Remaining qualifications:
- **Selmer orders.** Identifying S_ℓ with H¹_f of the adjoint uses the cited DFG/DDT/Dummigan theorems.
- **New denominators.** r_new and the Fourier old parts come from the integral Hecke algebra, which was not recomputed. All their stated arithmetic relations hold.
- **Bound (R).** The trace-lifting proof is long; it was read and its matrix identities were checked.

### 1.4 K_qual 22 → 21: every free clause of the coset file accounted for

[read] The coset file's statement is [`ExplicitWith vojtaConst ∧ AckermannBounds ∧ CutOutInWeight`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L412-L429). In the free register, computable budgets replace the printed ones. The structure of each clause is preserved ([F14 L14](astra_w19_frontier14_cluster1_satellites_and_uf.md#L14-L14)). Every free clause is generated:

| Clause | Source of the free version | Status |
|---|---|---|
| `ExplicitWith`: computability, jump domination, `AdditionLawsExist` | Unconditional, by Serre vanishing on A × A ([W18 L73](../wave-18/astra_w18_geometric_core_collapse_and_polyval.md#L73-L73), [L132](../wave-18/astra_w18_geometric_core_collapse_and_polyval.md#L132-L132)) | VERIFIED (reading) |
| `CosetsUniform` (jump⁴) and `OffCosetsWith` (jump⁵) | Height estimate (1), with a degree-free coefficient on h(t) and b_F(z), from Vojta's common-exception all-degree branch ([F14 L63–L78](astra_w19_frontier14_cluster1_satellites_and_uf.md#L63-L78)) | QUALIFIED (long proof) |
| `CosetListWith` (jump⁶) | Finite subgroup list, quotient and multisection, estimate (2) ([F14 L80–L89](astra_w19_frontier14_cluster1_satellites_and_uf.md#L80-L89)) | QUALIFIED (long proof) |
| `AckermannBounds` (`ack 17/18`) | The same estimates with free envelopes | Follows from the two rows above |
| `CutOutInWeight`, e(g) = (g+2)^{2(g+2)²} | Y = ∩_{h ∈ H₀}(X + h), H = Stab(Y); exponent 2r² + 2r + 1 ≤ 2(g+2)² ([F14 L91–L95](astra_w19_frontier14_cluster1_satellites_and_uf.md#L91-L95)) | Exponent VERIFIED; degree bookkeeping QUALIFIED |

[computed] The key literal fact holds. In [Vojta L334–L345](../../statements_only/statements_only/VojtaConjecture.lean#L334-L345), the all-degree branch has the common exception `max (G g) B`, with B = T g ⌊ε⁻¹⌋ independent of the field. Its error 2^B (B + weilTerm) log(2[F:ℚ])^B (1 + logRoot F) enters additively, so the field degree never multiplies h(t) or b_F(z).

The register checks:
- **Digests.** The F13 gate digests reproduce. Adding Vojta ⇒ EFC and Vojta ⇒ EF gives 48 free gates with digest `c00987fa…`.
- **Blocks.** My fixed-point code finds 21 singleton mandatory blocks, and their closure is all 41 files. The printed register stays at 28, and the SCC counts are 37/40.
- **Sensitivity.** Deleting Vojta ⇒ EFC restores 22, and Vojta ⇒ EF is redundant.

So K_qual = 21 holds exactly as far as the gate does, and the gate is a long paper proof that I read without finding a gap.

### 1.5 Cluster 7: the fibre obstruction and the Gate C ordering: VERIFIED

[computed] The fixed-sum, fixed-product fibre is the complete intersection of degrees (1, h) in ℙ^h:
- **Geometry.** Its canonical class is 0. The restricted Hessian I + 𝟙𝟙ᵗ has determinant h. For h ≥ 3, fixing all but three coordinates gives a plane cubic through every point, so curves of genus ≤ 1 sweep every fibre.
- **Arithmetic over ℚ.** On x + y + z = 0, xyz = p, the map X = −4p/x, Y = 4p(y − z)/x lands on Y² = X³ + 16p². It sends (1, 2, −3) to (24, −120). There x(2P) = 96/25 is not integral, so P has infinite order by Nagell–Lutz, and the fibre has infinitely many off-diagonal rational points ([`6ac485a` §2](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L83-L91)).
- **Mixed powers.** The genus formula gives (2,5) ↦ 2 and (3,4) ↦ 3, and every total ≤ 6 gives genus ≤ 1. The minimum of w + 2k − 1 is 10, so the loss is 9/10 and the growth exponent 11/10.

[derived] **Gate C note.** The conditional exponents are 11/10 (mixed powers) and 6/5 (the genus-two sextic Y² = Π(s² − 4pᵢ), which is squarefree). The unconditional ones are 5/4 (T ≪ N^{3/4} by Elekes and complex Szemerédi–Trotter) and 1519/1139 = 4/3 + 1/3417 (Basit–Lund, split at K = |A|^{6/1139}). In exact rationals:

11/10 < 6/5 < 5/4 < 4/3 < 1519/1139 < 4/3 + 10/4407.

Hence `UniformMordell ⇒` 6/5 (loss N^{9/10}) is strictly weaker than what is known unconditionally, and it transfers zero strength to `ErdosSzemeredi`. The UniformBombieriLang power-coset statement ([C7 L63–L79](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L63-L79)) is a different, genuinely conditional many-fold claim. It is QUALIFIED as a long geometric proof.

### 1.6 Self-square Artin orders at a zeta zero: VERIFIED

[computed] The verifier builds A₅, S₅ and SL₂(5) from scratch. Its character tables equal those of [Appendix I](astra_w19_blind_twin_w19_6p3_benchmark.md#L257-L385), up to class order and same-dimension label swaps. It reproduces:
- **Counts.** Raw, nontrivial, projected, B and M columns: 17/8/15/6/6, 43/24/41/13/9 and 32/20/30/12/12. All six printed normal lists are exactly the facets.
- **The principal-face criterion.** For every nonempty S, max_{i∈S} d_S(u_S)_i ≥ 0 ([L20–L29](astra_w19_blind_twin_w19_6p3_benchmark.md#L20-L29)). It agrees with direct copositivity sampling on 150 random matrices.
- **Sharp compensation formulas** ([L37–L44](astra_w19_blind_twin_w19_6p3_benchmark.md#L37-L44)). For A₅ 3a: v = max(0, ⌈k²/m⌉ + k − m), count k + max(k, v), weighted 3k + 4(k − v)₊ + 5v. For 2.A₅ 2a: r = max(0, ⌈k²/m⌉ − m), count k + r, weighted 4k + 3r. These hold for 50 attaining vectors (m, k ≤ 5) against all 31/511 face tests, with PSD + nonnegative certificates. They are minimal in 13 exhaustive checks.
- **m = k = 1.** This gives 2 compensating zeros for A₅ 3a and 1 for SL₂(5) 2a. The face matrix D[3a, 4] has determinant −2.
- **The Sym^j strengthening** ([L48](astra_w19_blind_twin_w19_6p3_benchmark.md#L48-L48)). Sym⁷(2b) = 2a + 6s, and c = (1,2,0,0,1,0,0,0,0) gives Q = −2. The least compensating multiplicity rises to 2, attained by (1,−1,0,0,1,0,0,0,1) at dimension cost 9. All 36 cheaper vectors fail the Sym^j system (j ≤ 30).

So poles of every depth survive every reducible self-square test at every m ≥ 1. The abelian-twist and cone-duality statements are QUALIFIED (read).

### 1.7 Errata and nits

1. **[`9cd024e` L155](astra_w19_frontier14_cluster1_satellites_and_uf.md#L155-L155) (nit).** "Even the infimum of these exponents exceeds it by 1/6" is true for ℓ ≥ 3, where α(2, 3) = 1/3. But [`ClassGroupTorsionWith`](../../statements_only/statements_only/ClassGroupsAndFields.lean#L66-L68) admits every 0 < l ≤ g. At (d, ℓ) = (2, 2) the EV exponent is 1/2 − 1/4 = 1/4, an excess of 1/12. The conclusion stands. Genus theory makes the quadratic 2-torsion case irrelevant anyway.
2. **Scope (not an error).** In [`cc78e1d` L7](astra_w19_blind_twin_w19_6p3_benchmark.md#L7-L7), "an absolutely simple ternary Jacobian has onset four" is the local d₀ over ℚ₃. Its global first gluing power still lies in [4, 16] ([`6ac485a` List A](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L264-L269)).

## 2. Block 1 ledger: `6c1aa0c` + `cc78e1d` Part III + `6ac485a` §4–§6 (29 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| B1-01 | Normalization s_w = e_K v(c) = v_L(c)/e; the old capped ratio N_p u e e_K v_p(e) is normalization-invariant and grows in the ℚ₂(2^{1/n}) tower ([L16–L18](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L16-L18)) | Savings 1/16, 1/32, 1/64, 1/128 = 1/(8n) recomputed; agrees with the flagship audit's finding that the e_K growth is real for the old proof | VERIFIED |
| B1-02 | Depth lemma t_σ ≤ w(p)/(p−1) ([L28](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L28-L28)) | Binomial lemma for p ≤ 7, k < 400; desk proof including w(D^j π) ≥ w(π) + j t_σ (§1.1) | VERIFIED |
| B1-03 | The cut ring has characteristic p; q-th roots only on finite constants; binomial errors ≥ w(p) ≥ B; coefficient extension of degree uP_p ([L30–L38](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L30-L38)) | Desk re-derivation; no e_K, no perfectness of function-field residues | VERIFIED |
| B1-04 | Thickening p^j ≤ 4; halving (P_p, F_p) = (4,16), (3,6), (1,1); optimized F_σ ≤ 7, 4, 1 saving b/F_σ per stage ([L32–L36](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L32-L36), [L70–L76](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L70-L76)) | Cyclotomic products ≤ 4^h with equality only at −1; Φ₈(1) = 2; telescoping cuts | VERIFIED |
| B1-05 | Cyclic prime descent costs ≤ (p−1)b from one comparison ([L194](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L194-L194)) | w(p) − (p−1)t = (p−1)γ(u) from σθ − θ = (ζ_p − 1)θ | VERIFIED |
| B1-06 | Outcome A: H(e,p,u) = uP_p − 1 + F_p e(e−1), and d ≥ uP_p − 1 + Σ F_σ, attained and independent of e_K ([L22–L26](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L22-L26), [L64–L68](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L64-L68)) | e_K cancels at every step (B1-02 to B1-05); inherited Raynaud chart, simultaneous approximation and full-wedge interpolation read, not re-derived | QUALIFIED |
| B1-07 | B_g = Π q^{Σ⌊2g/(q^j(q−1))⌋} with e ∣ B_g; C(g), D_suff(g) ([L42–L51](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L42-L51)) | q-parts of \|Sp_2g(𝔽_ℓ)\| at three primitive ℓ per q, g ≤ 6; B₂ = 5760; 2-exponent 3g + Σ⌊g/2^j⌋ | VERIFIED |
| B1-08 | The dimension-only bound is below B_g for all g ≥ 2 ([L76](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L76-L76)) | Computed for g ≤ 8; for all g the bound is < 11E, 7E, 2E against cofactors ≥ 45, 640, 128 (minimal at g = 2) | VERIFIED |
| B1-09 | Every surface stabilizes by 428 = 3 + 11·7 + 116·3; mixed/toric 168; at 3, 58; at 5, 8 ([L78](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L78-L78)) | W built in Sp₄(𝔽₁₁) with element census 1/11/68/48; noninvolutions have an eigenvalue ≠ −1, so F_σ ≤ 3 | VERIFIED |
| B1-10 | Subgroup census of W by −I and the index ≤ 2 facts ([C7 L142–L153](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L142-L153), [BT L162](astra_w19_blind_twin_w19_6p3_benchmark.md#L162-L162)) | 256 subgroups, [0,1,27,79,79,31,7,1] / [1,10,12,8,0,0,0,0]; 7 index-two subgroups contain ΔQ₈ and (−1,1); H₁ = base when \|H₁\| = 64; 36 squares to −I | VERIFIED |
| B1-11 | d ≥ 229 suffices for every abelian surface, case table 204/204/224/229 ([BT L147–L171](astra_w19_blind_twin_w19_6p3_benchmark.md#L147-L171)) | Exhaustive (H, H₁, H₂) search in a relaxed superset: maximum exactly 229, case maxima 165/181/221/229 (§1.2) | VERIFIED |
| B1-12 | Constraints and improved savings: H₂ elementary abelian of order ≤ 4, H₁ free of order 8; F ≤ 2 when σ² = −I in H₁; F_{−I} ≤ 4 by [2] = VF ([BT L153–L160](astra_w19_blind_twin_w19_6p3_benchmark.md#L153-L160)) | Φ₈ on all 48 elements and rank ≤ 2 recomputed; square-zero rigidity and two-row saving arguments read | QUALIFIED |
| B1-13 | Slope formula s_w = a/10 − max(0, εa − 5h)/(60ε); compact type (εa + h)/(12ε); denominators divide 720 ([L88–L92](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L88-L92)) | Branch denominators divide lcm(10, 48, 36, 12) = 720; the formula itself is cited (Liu stable types) | QUALIFIED |
| B1-14 | Rational certificates: slope 143/48 at 2 with orders (7,16,18,23,30); slope 43/36 at 3 with (3,7,7,10,12) ([L94–L101](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L94-L101)) | Igusa–Clebsch from Mestre transvectants = Igusa root sums at 120 digits; I₁₀ = disc; Liu J's; coefficient mutation rejected | VERIFIED |
| B1-15 | Odd-prime lower bound n ∣ M(g) for n = q^a with φ(n) ≤ 2g; the 2/5 slope at n = 5; the wild 9/10 test at 5 ([L109](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L109-L109), [L121](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L121-L121)) | Half-block sums ≡ (q²−1)/8, a unit, for q ≤ 13, a ≤ 3; Y² = X⁵ − X special fibre; 5v − 3v = 9/10 | VERIFIED |
| B1-16 | M_pp(2) = D_pp(2) = 720; D(2) = M(2) ∈ {720, 1440, 2880} via the central sign ([L82–L86](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L82-L86), [L103](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L103-L103), [L113](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L113-L113)) | lcm(48, 36, 5) = 720 > 428; 2880 = B₂/2; upper bounds use B1-13 and the read central-sign descent | QUALIFIED |
| B1-17 | Height identity at d = B_g and local-to-global denominator transfer ([L111–L117](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L111-L117)) | Read; depends on the attained tail (B1-06) and smooth-atlas density | QUALIFIED |
| B1-18 | Binary tetrahedral test: ψ₃(x+1) has 2-orders (2,2,3,2,0), slope 1/3, wild index 24 ([L105](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L105-L105)) | ψ₃(x+1) = 3x⁴ + 12x³ + 24x² + 36x + 20; single Newton slope 1/2; v₂(Δ) = 4, j integral | VERIFIED |
| B1-19 | Bolza first glues at 4 with scalar 2⁻⁶ ([L127](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L127-L127)) | Costs 29/16, 51/16, 73/16, 6 (inherited from `39e59bb`, audited at 7cf4cd5); first integral and attained power 4 | VERIFIED |
| B1-20 | C₃: discriminant 2²3¹²7·65449², nodes at 7 and 65449, 2-adic Igusa orders (7,5,8,8,10), potential smooth reduction with slope 1 ([L128](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L128-L128)) | Discriminant, resultant 65449, node structure and valuations recomputed | VERIFIED |
| B1-21 | C₃ glues for d ≥ 34: \|P\| ≤ 32 from t¹⁶ + a⁴t⁸ + a²t² + t = 0, F_ι ≤ 3 ([L130–L132](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L130-L132)) | Lifting identity u² = z gives the additive polynomial; 1 + 30 + 3 = 34; Cartier argument read | QUALIFIED |
| B1-22 | C₃ dyadic certificates: G of degree 16, leading −95, slope 1/4; T⁴ − 2 slope 15/8; residual (Y²+Y+1)⁸; all 240 root differences of value 1/2 ([C7 L163–L172](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L163-L172)) | All recomputed; the difference polynomial of degree 240 has one Newton slope 1/2 and v₂(disc G) = 120 | VERIFIED |
| B1-23 | C₃ dyadic inertia exactly 16, lower breaks 1 and 5, upper slope 3/2, Swan 6, conductor exponent 10 ([C7 L174–L195](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L174-L195)) | Commutator pairing nondegenerate on the 16 translations over GF(2^m), so the involution lies in inertia; Herbrand φ(5) = 3/2, Swan 4·3/2 = 6; the partial-sum orders 4, 8, 12, 15 were read | QUALIFIED |
| B1-24 | C₃ glues with 6^{−d} for every d ≥ 16 ([C7 L197–L201](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L197-L201)) | 1 + 14 + 3 = 18 from the coset bound; the improvement to 16 by the explicit quadratic model was read | QUALIFIED |
| B1-25 | J₃ is absolutely simple ([BT L137–L143](astra_w19_blind_twin_w19_6p3_benchmark.md#L137-L143)) | N₁ = 13, N₂ = 145 at 11; P irreducible; resultant 11⁴(T−1)⁴Q₁Q₂² with primitive nonmonic quartics, so no power of Frobenius splits | VERIFIED |
| B1-26 | E₁ × B has exact d₀ = 6 (profile 7/8, …, 41/16, d/2); J₃ has local d₀ = 4 at 3 (7/6, 19/9, 55/18, 4) ([BT L122–L137](astra_w19_blind_twin_w19_6p3_benchmark.md#L122-L137)) | Both profiles and defects recomputed from the printed formulas; the E₁ divisor values 5/8 and 7/16 and the J₃ charts are inherited from W17 | QUALIFIED |
| B1-27 | Jac(y² = 1 + 3x⁴ + x⁵): disc 65333, wild order 32, s = 4/5, attained by 33 ([BT L175–L179](astra_w19_blind_twin_w19_6p3_benchmark.md#L175-L179)) | Disc, factor patterns (5) mod 7 and (1,1,1,2) mod 71, J₁₀ = 2⁸·65333, s = 4/5 and 1 + 30 + 2 recomputed; the order-32 identification was read | QUALIFIED |
| B1-28 | Finite attainment under a fixed denominator M; countermodel α_d = ds + 1/d ([BT L183–L185](astra_w19_blind_twin_w19_6p3_benchmark.md#L183-L185)) | Discrete-lattice argument checked; the countermodel is subadditive with strictly positive, decreasing defects | VERIFIED |
| B1-29 | Fermat K3: minimum 11d/8 + 1/4 at the main divisor, c_∞ ≥ 1/4, 3 ≤ α₂ ≤ 7/2; second divisor 5d/4 + 1/2; open-chart supremum equality ([AD L146–L188](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L146-L188), [C7 L207–L249](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L207-L249)) | Deep and shallow coincidence bookkeeping desk-checked (net ≤ 1/4); the lifted-model identities were read; the global floor stays open, as the report says | QUALIFIED |

## 3. Block 2 ledger: `9d71548` + `cc78e1d` Part II (20 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| B2-01 | Exhaustive box counts 13/117/252/86 and the four quality maxima ([Z5 L11–L24](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L11-L24)) | Independent numpy radical-pair sieve (`--census`) | VERIFIED |
| B2-02 | 25 census rows and 6 named triples: primitivity, k, R, ω, q, log₂(c/N), log₂(odd), m = old·2^v·odd = Brandt product ([Z5 L28–L71](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L28-L71)) | Recomputed; digits within half an ulp; Brandt products and odd parts consistent | VERIFIED |
| B2-03 | Frey minimal model: v₂(Δ_min) = 2k − 8, so 32 ∣ abc ⇔ N = R even and semistable; controls 1+80 and 16+16807 ([Z5 L13](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L13-L13)) | Own Tate algorithm on all 31 rows and both controls | VERIFIED |
| B2-04 | Modular degrees m_f and optimal curves ([Z5 L45–L71](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L45-L71), [L438–L450](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L438-L450)) | PARI `ellisomat` + `ellmoddegree`: minimal degree equals m on all 31 classes; optimal n_p vectors of rows 3, 12, 21 | VERIFIED |
| B2-05 | Record 121 + 48,234,375 = 48,234,496: N = 53,130, q = 1.62599, k = 21, m = 1,579,253,760; four curves, no 3-isogeny; 7-unit non-cube ([Z5 L3](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L3-L3), [L67–L68](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L67-L68)) | All recomputed (Vélu class, Tate, PARI degree) | VERIFIED |
| B2-06 | Record r_new = 2⁷·315 and adjoint Selmer orders 9, 5, 7 ([Z5 L271](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L271-L271)) | Relaxed 729 at NP = 1,859,550, local 9·9, so S₃ = 9; S₅ = 5, S₇ = 7, S₁₇ = 1; r_new from the unrecomputed Hecke algebra; Selmer identification cites DFG/DDT | QUALIFIED |
| B2-07 | N = 2,534: 7 + 181² = 2¹⁵ has wholly odd r_new = 3²·5³ = 1125, S₃ = 9, S₅ = 125 ([Z5 L49](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L49-L49), [L269](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L269-L269)) | m = 49,500 (PARI), optimal orders (44, 1, 2), S arithmetic; Fourier old part 44 not recomputed | QUALIFIED |
| B2-08 | N = 39,270 reversal: 1792 at the higher quality and smaller k versus 2080; control 2⁷·9; all c odd ([Z5 L124](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L124-L124)) | Rows 23–25 recomputed; reversal and parities hold; r_new values inherited | QUALIFIED |
| B2-09 | Lattice transfer [r_n/r_B]_P ≤ c^{o(1)}; ratio tally ([Z5 L75–L80](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L75-L80)) | Tally {1: 14, 2: 10, 8: 1} and r_B ∣ r_n recomputed; transfer argument read | QUALIFIED |
| B2-10 | New dimensions of S₂(Γ₀(N)) at the 11 levels ([Z5 L184–L196](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L184-L196)) | Genus and Möbius newform formula recomputed | VERIFIED |
| B2-11 | Sign bound r_{n,s} ∣ r_n ∣ 2^w r_{n,s} ([Z5 L165–L169](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L165-L169)) | Idempotent algebra: 2^w e_s ∈ 𝕋 for the w commuting involutions | VERIFIED |
| B2-12 | Residual-degree Sturm bound v₂(r_n) ≤ w + ⌊D log₂(4√B)⌋ and D_{s,2} ≥ 4 + 2δ − o(1) ([Z5 L173–L180](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L173-L180), [BT L74–L90](astra_w19_blind_twin_w19_6p3_benchmark.md#L74-L90)) | Threshold arithmetic verified; the norm argument was read | QUALIFIED |
| B2-13 | Parity model: pairwise versus collective dyadic depth ([Z5 L182](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L182-L182), [BT L88](astra_w19_blind_twin_w19_6p3_benchmark.md#L88-L88)) | Denominator 4^d with pairwise modulus 4 computed for d ≤ 5 | VERIFIED |
| B2-14 | Formulas (1), (2), (2a): [m_f]_ℓ = S_ℓB_ℓ/h_ℓ, C_{p,ℓ} = m·gcd(m, p−1, u), [N]₃C₃,₃ = 3^{v₃(n₃)} ([Z5 L211–L241](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L211-L241)) | 35 proven-entry local products recomputed from PARI optimal curves; the proofs cite DFG/DDT/Dummigan | QUALIFIED |
| B2-15 | The Selmer table's 18 rows ([Z5 L277–L298](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L277-L298)) | Every odd prime of m listed; S·local = [m]_ℓ; /old = [new]_ℓ; exceptional rows consistent | VERIFIED |
| B2-16 | One-sided bound (R) at reducible 3 and at 2 ([Z5 L302–L366](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L302-L366)) | AB + BA trace identity and the M_g relations checked; derivative-lifting proof read | QUALIFIED |
| B2-17 | (3), (4), (4a): D₂E_exc S_G = r_n u_G/B_G; abc ⇔ r_n ≪ N^{2+ε}; a failure forces D₂ Π S_ℓ(F) ≥ N^{2+δ−o(1)} ([Z5 L368–L395](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L368-L395)) | Read; rests on B2-14, B2-16 and Part 1's c^{o(1)} bounds | QUALIFIED |
| B2-18 | Genus-four pullback and the two-way equivalence (5) on irreducible O[3] ([Z5 L399–L408](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L399-L408)) | Monodromy order 12, base genus 0, s⁵ pullback genus 4 (Riemann–Hurwitz), loss δ/(5 + 4δ); finiteness by Faltings | VERIFIED |
| B2-19 | log m_f ≪ N^{1/3}(log 3N)³ and v₂(r_n) ≤ log₂ m_f ([BT L94–L112](astra_w19_blind_twin_w19_6p3_benchmark.md#L94-L112)) | E¹² bridge and K(x)K(1−x) ≥ π²/4 verified; Stewart–Yu cited | QUALIFIED |
| B2-20 | Matched-changes table and its tallies ([Z5 L107–L119](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L107-L119)) | All 9 excess ratios, Δv₂, odd and new-order ratios recomputed; rises/ties/falls 6/2/1, 4/3/2, 7/2/0 | VERIFIED |

## 4. Block 3 ledger: `9cd024e` (16 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| B3-01 | Register: 48 free gates (digest `c00987fa…`), 21 singleton blocks generating all 41; printed 17 gates, 28 blocks; SCCs 37/40 ([F14 L174–L178](astra_w19_frontier14_cluster1_satellites_and_uf.md#L174-L178)) | Own fixed-point and SCC code on the reproduced F13 gate lists plus the two new gates | VERIFIED |
| B3-02 | The drop to 21 comes from Vojta ⇒ EFC alone; Vojta ⇒ EF already had a generator path from the coset file ([F14 L176](astra_w19_frontier14_cluster1_satellites_and_uf.md#L176-L176)) | Recomputed: deleting Vojta ⇒ EFC restores 22; EFC generates EF under the F13 gates, so Vojta ⇒ EF changes no closure | VERIFIED |
| B3-03 | Every clause of the coset file's statement is accounted for in the free register (§1.4) | Literal clauses at EFC L412–L429; W18 unconditional components; F14 §3 obligations | VERIFIED |
| B3-04 | Vojta's all-degree branch: common exception `max (G g) B` with field-free B and additive error ([F14 L74](astra_w19_frontier14_cluster1_satellites_and_uf.md#L74-L74)) | Literal anchors in VojtaConjecture L334–L345 | VERIFIED |
| B3-05 | Vojta ⇒ `CosetsUniform` and `OffCosetsWith` through (1) ([F14 L63–L78](astra_w19_frontier14_cluster1_satellites_and_uf.md#L63-L78)) | Gauss map/Abramovich, spreading out and effectivity read; no gap found | QUALIFIED |
| B3-06 | Vojta ⇒ `CosetListWith` through the finite subgroup list, quotient and multisection (2) ([F14 L80–L89](astra_w19_frontier14_cluster1_satellites_and_uf.md#L80-L89)) | Read; no gap found | QUALIFIED |
| B3-07 | Subgroup and translate are cut out in degree (g+2)^{2(g+2)²} ([F14 L91–L95](astra_w19_frontier14_cluster1_satellites_and_uf.md#L91-L95)) | 2r² + 2r + 1 ≤ 2(g+2)² for r < g + 2 verified; stabilizer construction read | QUALIFIED |
| B3-08 | Lang–Silverman: printed gap from a generating clause and rational torsion; Ackermann absorption ([F14 L20–L24](astra_w19_frontier14_cluster1_satellites_and_uf.md#L20-L24)) | ack(j+1, x) ≥ ack(j, x+1), ack 3 x ≥ 2^x, 2^z ≥ 2z², jump monotonicity | VERIFIED |
| B3-09 | Lang–Silverman lattice packing: count ≤ τq^r with q = 1 + ⌊2√(βT)⌋ ([F14 L26](astra_w19_frontier14_cluster1_satellites_and_uf.md#L26-L26)) | Packing argument and 1 + ⌊2x⌋ ≤ 2(1 + ⌊x⌋) checked | VERIFIED |
| B3-10 | Relative abc gives the moving Fermat twists and all genus-0/1 Siegel inputs (S) by halving and the sign quotient ([F14 L32–L55](astra_w19_frontier14_cluster1_satellites_and_uf.md#L32-L55)) | Slope literals E = 2^40960 at t = 3 and 2^{4096·864} at t = 0, and the 1/16 margin, verified; descent read | QUALIFIED |
| B3-11 | SharpMordell: seven (free) or eight (printed) sufficient leaves reduce to four ([F14 L124–L144](astra_w19_frontier14_cluster1_satellites_and_uf.md#L124-L144)) | Read; post-pin F15 reduces further to one, consistently | QUALIFIED |
| B3-12 | Binary-form Shafarevich for degree ≥ 3 from Vojta or relative abc, with R_L ≤ R_K + S_K + log(r!) ([F14 L100–L122](astra_w19_frontier14_cluster1_satellites_and_uf.md#L100-L122)) | Different exponent bound J = d + d⌊log₂ d!⌋ + 1 verified; split-conic descent read | QUALIFIED |
| B3-13 | Trace cubic: Hessian 6^d Π X_i, transformation by a^d det(M)² ([F14 L168](astra_w19_frontier14_cluster1_satellites_and_uf.md#L168-L168)) | SymPy for d = 2, 3 with random M | VERIFIED |
| B3-14 | Field-count bridges κ = 2^{G(3^d+4)}, η_d = 2^{G_hyp(d+3)}, and the refined-multiplicity reverse ([F14 L149–L170](astra_w19_frontier14_cluster1_satellites_and_uf.md#L149-L170)) | Exponent bookkeeping read; inherits the archive's G functions | QUALIFIED |
| B3-15 | EV exponents 1/2 − 1/(2ℓ(d−1)); 1/3 and 5/12; ERH exponent < 1/(g+1) iff (g−1)ℓ(d−1) < g+1; D = −23 example ([F14 L153–L157](astra_w19_frontier14_cluster1_satellites_and_uf.md#L153-L157)) | All recomputed; nit: the stated excess 1/6 is 1/12 at (d, ℓ) = (2, 2) (§1.7) | QUALIFIED |
| B3-16 | Plane and superelliptic genera for the special Mordell inputs; Legendre duplication ([F14 L53–L57](astra_w19_frontier14_cluster1_satellites_and_uf.md#L53-L57)) | Riemann–Hurwitz and the duplication formula in SymPy | VERIFIED |

## 5. Block 4 ledger: `6ac485a` §1–§3 (12 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| B4-01 | The fixed-sum, fixed-product fibre is the (1, h) complete intersection with K = 0, swept by genus ≤ 1 cubics through every point for h ≥ 3 ([C7 L83–L87](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L83-L87)) | Adjunction; restricted Hessian determinant h for h ≤ 8; three-coordinate plane cubics | VERIFIED |
| B4-02 | V₃(0, p) ≅ Y² = X³ + 16p²; (1, 2, −3) ↦ (24, −120) of infinite order ([C7 L89](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L89-L89)) | Identity in SymPy; x(2P) = 96/25 (Nagell–Lutz) | VERIFIED |
| B4-03 | Mixed-power genera and the optimum 10 (loss 9/10, exponent 11/10) ([C7 L21–L37](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L21-L37)) | Genus formula over all exponent tuples k ≤ 4, entries ≤ 8 | VERIFIED |
| B4-04 | Power-class lemma q_m ≤ m a^m c/T^{m+1} and star counting ([C7 L27–L35](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L27-L35)) | Read | QUALIFIED |
| B4-05 | Balanced 6/5 through the genus-two sextic Y² = Π(s² − 4pᵢ) ([C7 L39–L43](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L39-L43)) | Squarefree sextic, a⁶ ≪ S²P³ ⇒ 6/5; triple-star deduction read | QUALIFIED |
| B4-06 | Ninth-power surface: 243 lines, K = 5H, degree 31; digit exponents 3/2 at h = 10 and 9/5 at h = 91 ([C7 L47–L59](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L47-L59)) | Arithmetic verified; the UBL surface count was read | QUALIFIED |
| B4-07 | UniformBombieriLang gives full additive exponent ℓ on one M(ℓ, d)-power coset ([C7 L63–L79](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L63-L79)) | Power-cover general-type step read | QUALIFIED |
| B4-08 | Basit–Lund: every exponent below 1519/1139 = 4/3 + 1/3417 ([C7 L95–L100](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L95-L100)) | Split K = \|A\|^{6/1139}: both limits equal 1519/1139 | VERIFIED |
| B4-09 | Unconditional asymmetric loss N^{3/4}, hence balanced 5/4 ([C7 L102](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L102-L102)) | Elekes line–point incidence over ℂ; exponent arithmetic | VERIFIED |
| B4-10 | Chain exponent 3/2 − 2^{−h} (11/8 at h = 3); Solymosi–Wong (12 − 9t + t²)/(8 − 5t): 31/22, 157/108 ([C7 L104–L114](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L104-L114)) | Recurrence and SymPy elimination | VERIFIED |
| B4-11 | Gate C: the UniformMordell route transfers no strength to `ErdosSzemeredi` ([C7 L7–L10](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L7-L10), [L255–L260](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L255-L260)) | 11/10 < 6/5 < 5/4 < 4/3 < 1519/1139; independently matched by the post-pin Fable audit | VERIFIED |
| B4-12 | Freiman and unit-equation many-fold exponent lJ/(J + D_l), and the height regime ([C7 L120–L134](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L120-L134)) | Read | QUALIFIED |

## 6. Block 5 ledger: `cc78e1d` Part I + Appendix I (11 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| B5-01 | Appendix I character tables of A₅, S₅, SL₂(5) ([BT L257–L385](astra_w19_blind_twin_w19_6p3_benchmark.md#L257-L385)) | Computed from scratch; equal up to class order and same-dimension label swaps; a mutated SL₂(5) value is rejected | VERIFIED |
| B5-02 | Principal-face criterion, exact for every integral order vector ([BT L14–L29](astra_w19_blind_twin_w19_6p3_benchmark.md#L14-L29)) | Proof checked; agrees with direct copositivity on 150 random matrices | VERIFIED |
| B5-03 | Column counts raw/nontrivial/projected/B/M ([BT L27](astra_w19_blind_twin_w19_6p3_benchmark.md#L27-L27), [L56–L58](astra_w19_blind_twin_w19_6p3_benchmark.md#L56-L58)) | 17/8/15/6/6, 43/24/41/13/9, 32/20/30/12/12 | VERIFIED |
| B5-04 | The printed normal lists are the facets of the cones | Validity, facet rank, and extreme rays equal generators, for all six lists | VERIFIED |
| B5-05 | A₅ 3a: count k + max(k, v), weighted 3k + 4(k − v)₊ + 5v ([BT L37–L42](astra_w19_blind_twin_w19_6p3_benchmark.md#L37-L42)) | Attaining vectors pass all 31 face tests; lower bound from the binary face and Hecke columns; exhaustive minimality for m, k ≤ 3 | VERIFIED |
| B5-06 | 2.A₅ 2a: count k + r, weighted 4k + 3r ([BT L37–L44](astra_w19_blind_twin_w19_6p3_benchmark.md#L37-L44)) | All 511 face tests; exhaustive minimality at (1,1), (1,2), (2,2), (2,3) | VERIFIED |
| B5-07 | m = k = 1 examples; D[3a, 4] has det −2; m = 0 forces nonnegative orders ([BT L46](astra_w19_blind_twin_w19_6p3_benchmark.md#L46-L46)) | Recomputed | VERIFIED |
| B5-08 | Formal Sym^j strengthening: Sym⁷(2b) = 2a + 6s, Q = −2, cost 9, two zeros ([BT L48](astra_w19_blind_twin_w19_6p3_benchmark.md#L48-L48)) | Newton-recurrence symmetric powers for j ≤ 30; dominance certificate; all 36 cheaper vectors fail | VERIFIED |
| B5-09 | Poles of every depth survive every reducible self-square test at every m ≥ 1 ([BT L5](astra_w19_blind_twin_w19_6p3_benchmark.md#L5-L5)) | Follows from B5-05, B5-06 and B5-08 for all k | VERIFIED |
| B5-10 | External abelian twists all tested at once ([BT L52](astra_w19_blind_twin_w19_6p3_benchmark.md#L52-L52)) | Read | QUALIFIED |
| B5-11 | Projected joint orders = integral dual of B; anti-circularity theorem ([BT L31](astra_w19_blind_twin_w19_6p3_benchmark.md#L31-L31), [L56–L60](astra_w19_blind_twin_w19_6p3_benchmark.md#L56-L60)) | Facets verified (B5-04); sufficiency for large m was read | QUALIFIED |

## 7. Gate C strength ledger (six anchors)

[derived] The anchors and benchmarks are those of the pinned ledger ([Gate C anchors](../../STRENGTH_LEDGER.md#L16-L21)). No anchor is proved.

| Universal anchor | Benchmark | What the audited results establish | Audit status |
|---|---|---|---|
| **`ANCHOR-ABC`** | `ABC-QUAL-FREY` | Qualitative abc ⇔ r_n ≪ N^{2+ε} ⇔ D₂ Π_odd S_ℓ ≪ N^{2+ε} on the irreducible-O[3] subfamily via the genus-four test; a failure forces D₂ Π S_ℓ(F) ≥ N^{2+δ−o(1)}; Stewart–Yu gives log m_f ≪ N^{1/3}(log 3N)³ | Equivalence VERIFIED as an implication web (genus four, exponent loss); quantitative inputs QUALIFIED; no arrow to the benchmark |
| **`ANCHOR-AXD`** | `AXD-DYADIC` | r_{n,s} ∣ r_n ∣ 2^w r_{n,s}; a purely dyadic excess needs D_{s,2} ≥ 5; the census splits dyadic and odd parts on 25 rows; the C₃ dyadic inertia is a reduction statement | Census and sign bound VERIFIED; benchmark untouched |
| **`ANCHOR-ERH`** | `ERH-F12-SIZE` | ERH saves on class-group torsion via EV (1/3, 5/12); the period identity does not bound 1/A(O) | No zero-location result; untouched |
| **`ANCHOR-ARTIN`** | `ARTIN-A5-PAIR` | Self-square positivity at any base-zero multiplicity m ≥ 1 admits poles of every depth (sharp 2/1, rising to 2 with Sym^j) | VERIFIED as an obstruction; no pair holomorphy |
| **`ANCHOR-DED`** | `DED-A5-RHO4` | Projecting a trivial induction introduces a zeta quotient; Artin ⇒ both Dedekind clauses through the registered factorizations | Untouched |
| **`ANCHOR-GEOM`** | `GEOM-INTERFACE` | e_K-free attained stabilization (428, then 229), M_pp(2) = 720, B_g height identity, C₃/J₃ tests, K3 c_∞ ≥ 1/4, finite attainment; register 21/28 | Local arithmetic VERIFIED; the global height identity and stable-height inequalities stay open |

## 8. List A: uncertainties, errata and follow-up spot-checks

1. **Inherited stabilization machinery.** Outcome A, and with it 428 and 229, still rests on three inputs: the pinned Raynaud chart (`39e59bb`, inequalities audited at 7cf4cd5), the W17 simultaneous approximation, and the `8d84bc4` full-wedge interpolation (B1-06).
2. **Improved surface savings.** F ≤ 2 for σ² = −I and F_{−I} ≤ 4 use square-zero rigidity and two-row savings, read but not re-derived. Without them the exhaustive maximum would exceed 229 (B1-12).
3. **Surface denominators.** M_pp(2) = 720 uses the cited slope formula. The 2-part of M(2) for non-principally-polarized surfaces is undecided, as is the true maximum in [6, 229] (B1-13, B1-16).
4. **C₃ filtration.** The partial-sum orders 4, 8, 12, 15 and the improvement from 18 to 16 copies were read, not recomputed. The first global power lies in [4, 16] (B1-23, B1-24).
5. **Hecke denominators.** r_new, the Fourier old parts and r_B were not recomputed. All stated arithmetic relations hold and m is PARI-confirmed (B2-06 to B2-09).
6. **Cited theorems.** DFG/DDT/Dummigan for (1)/(2a); Stewart–Yu; Basit–Lund; Ellenberg–Venkatesh Theorem I; Liu stable types (B1-13, B2-14, B2-19, B3-15, B4-08).
7. **Coset file.** The free Vojta ⇒ EFC gate rests on a long paper proof (Gauss map/Abramovich, spreading out, quotient and multisection). K_qual = 21 holds exactly as far as this proof does (B3-05 to B3-07).
8. **Erratum (nit).** In `9cd024e` L155 the excess is 1/12 at (d, ℓ) = (2, 2), not 1/6. The conclusion is unaffected (B3-15).
9. **Not audited in depth.** The `6c1aa0c` §6 torsor onsets (7d/4 + 5/36 from d = 5, and the dyadic quartic) and the `cc78e1d` Part IV interface table were read only.
10. **K3 floor.** The lifted-model identities behind 11d/8 + 1/4 were read. The global floor remains open between 1/4 and the input endpoint 3/8 (B1-29).

## 9. List B: high-impact load-bearing claims certified by the second family

1. **e_K-free stabilization.** Every place where absolute ramification could enter is closed: depth, cut ring, root map, coefficient degree, cyclic layer and cancellation (B1-01 to B1-05).
2. **The 229 surface bound.** The exhaustive subgroup search over W in Sp₄(𝔽₁₁) gives exactly 229. The census of W matches `6ac485a` §4 entry for entry (B1-09 to B1-11).
3. **720 from below.** Exact Igusa certificates 143/48 and 43/36, the odd-prime 2/5, and B_g as the symplectic Minkowski number (B1-07, B1-14, B1-15).
4. **The Z5 Part 2 census.** The box enumeration, all 31 Frey rows, PARI modular degrees, the record class and its Selmer arithmetic, the matched-changes table and the N = 39,270 reversal (B2-01 to B2-05, B2-20).
5. **The genus-four test family.** The two-way abc equivalence on irreducible O[3] loses only δ/(5 + 4δ) (B2-18).
6. **The register.** 21/28, the Vojta ⇒ EFC sensitivity, and the literal common-exception all-degree branch of Vojta (B3-01 to B3-04).
7. **Cluster-7 geometry and Gate C ordering.** Every fixed-sum, fixed-product fibre is swept by genus ≤ 1 curves and has rank-positive rational fibres. The UniformMordell exponents are dominated by Elekes and Basit–Lund (B4-01 to B4-03, B4-11).
8. **Self-square Artin obstruction.** Exact character tables, facets, and sharp compensation counts 2 and 1, rising to 2 with Sym^j, at every m ≥ 1 (B5-01 to B5-09).

## 10. Verifier stages

[computed] Timings come from the run that generated this report: total 32.5 s including `--selftest`, `--census` and `--gp`. `--selftest` adds 23 mutation controls, all rejected.

| Stage | Measured (s) | Checks | Code |
|---|---:|---|---|
| `custody` | 0.6 | TAR size and SHA-256; 41 `.lean` members byte-equal to the pinned tree; report SHA-256 at the pin and in the tree; first-add commits; commit span from `7cf4cd5`; drift touches no audited input | [L540–L564](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L540-L564) |
| `anchors` | 0.0 | 21 + 9 definition anchors in the coset and Vojta files; literal clauses (jump⁴ to jump⁶, ack 17/18, cut-out degree, common exception, additive error, abc slope literals, `ClassGroupTorsionWith` range) | [L570–L613](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L570-L613) |
| `block1_cuts` | 0.7 | (P_p, F_p) cuts and per-stage savings; binomial depth lemma; thickening degrees; B_g against \|Sp_2g(𝔽_ℓ)\|; 428, 168, 58, 8, 33, 34; Bolza costs; E₁ × B onset; countermodel; half-block units; 720 | [L620–L733](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L620-L733) |
| `block1_W` | 0.3 | W in Sp₄(𝔽₁₁): element orders, Φ₈, 256-subgroup census, index-two subgroups, exhaustive (H, H₁, H₂) maximum 229 | [L743–L865](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L743-L865) |
| `block1_igusa` | 0.1 | Mestre transvectants against Igusa root sums; I₁₀ = disc; orders and slopes 143/48, 43/36; Liu inequalities; C₃ discriminant and valuations; order-32 quintic | [L875–L1036](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L875-L1036) |
| `block1_jac` | 0.4 | J₃ point counts, irreducibility and resultant; J₃ local d₀ = 4; Herbrand and Swan for C₃; G, all 240 root differences, (Y²+Y+1)⁸; commutator pairing (inertia 16) | [L1039–L1209](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L1039-L1209) |
| `block2` | 0.0 | 31 Frey rows by an own Tate algorithm; digits; Brandt products; tallies; N = 39,270 reversal; N = 53,130 excess; matched-changes table; record class and Selmer arithmetic; 18 Selmer rows; 11 new dimensions | [L153–L418](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L153-L418), [L1216–L1378](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L1216-L1378) |
| `block2_algebra` | 0.1 | AB + BA trace identity; monodromy of order 12 and the genus-four pullback; δ/(5 + 4δ); Sturm threshold; parity model; K(x)K(1−x) ≥ π²/4 | [L1381–L1468](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L1381-L1468) |
| `block2_census` | 0.9 | Independent radical-pair sieve: 13/117/252/86 and the four maxima | [L1471–L1534](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L1471-L1534) |
| `block2_gp` | 24.3 | PARI/GP `ellisomat` and `ellmoddegree` on all 31 classes; optimal orders; 35 local products | [L1537–L1608](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L1537-L1608) |
| `block3` | 0.6 | F13 digests; 48 free gates (`c00987fa…`); 21 singleton blocks; printed 28; SCCs 37/40; Vojta ⇒ EFC sensitivity; Ackermann, cut-out, packing, EV and Hessian lemmas | [L1615–L1758](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L1615-L1758) |
| `block4` | 0.0 | Fibre map and x(2P) = 96/25; Hessian det h; mixed-power genera and optimum 10; Basit–Lund, Elekes, chain and Solymosi–Wong exponents; Gate C ordering | [L1764–L1832](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L1764-L1832) |
| `block5` | 2.5 | A₅, S₅, SL₂(5) character tables; column counts; facets; criterion against sampling; compensation formulas and minimality; det −2; Sym^j certificate | [L425–L534](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L425-L534), [L1839–L2135](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L1839-L2135) |
| `privacy` | 0.0 | 0 hits in the verifier and this report | [L2141–L2153](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L2141-L2153) |
| `ledger` | 0.0 | Ledger IDs contiguous; header table equals the tallies; total row; the report quotes the verifier SHA-256 | [L2156–L2175](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L2156-L2175) |
| `selftest` | 2.0 | 23 mutation controls, each rejected | [L2178–L2233](../checks/opus55_audit_w19_post04bcf62_five_commits_check.py#L2178-L2233) |

## 11. Reproduction and deliverables

[read] From the repository root:

```
uv run --offline --with sympy --with numpy python3 -B attacks/checks/opus55_audit_w19_post04bcf62_five_commits_check.py --selftest
```

Add `--census` for the box re-enumeration (about 1 s). Add `--gp PATH` with a PARI/GP binary for the modular-degree and optimal-curve cross-check (about 25 s). Verifier SHA-256: `f420c8bcd59ee15d3f90a5ede51b2029aa85b8f9851c0229933d8f6661538357`.
