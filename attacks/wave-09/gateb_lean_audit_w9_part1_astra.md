# Stage B · Gate B Lean audit 16 · Wave 9, batch 1

**Mechanical Gate B passes for all three modules at `02c5b21df381a1e414abd9d40aa6cc1dce045089`.** The pinned corpus has **60/60 tracked modules, 48,695 physical lines and 7,295 stored declarations**. Wave 9 adds 2,816 lines, 398 stored declarations and 349 kernel theorems. All 398 axiom sets matched an independent `#print axioms` run. [Audit #15 census](../wave-08/gateb_lean_audit_w8_part2_astra.md#L13-L45) · *Verification routine* *(private archive)*

| Candidate | Gate-A v3 verdict on the committed exports |
|---|---|
| W9-01 | 11 [lean-direct] pluriform interface theorems and 29 [lean-helper] results. The 2-adic example separates the two carrier quantifiers. The genus-2 section count, determinant geometry and uniform evaluation estimate still require geometric identifications. [Sources](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L337-L350) · [Pluriform interfaces](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L516-L653) |
| W9-02 | 20 [lean-direct] and 38 [lean-helper]. The archive Ogg bound is unconditional for types I and II. The general rational first-conjunct theorem has an explicit radical premise. A **separate kernel-replayed audit proof** discharges it on the full semistable locus and handles both exceptional invariants. [Committed theorem](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L570-L582) · [Semistable audit proof](#semistable-audit-proof) |
| W9-03 | 48 [lean-direct] and 33 [lean-helper] by mathematical claim. The archive's first two inequalities are redundant at the same parameters when $g\ge2$ and $\varepsilon\ge0$. The discriminant-277 certificates are about a specific polynomial. Constructing the scheme and its archive `IsStable` proof remains open. [Exact equivalence](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L735-L769) · [All 81 verdicts](#all-81-public-w9-03-theorems) |

The three source files contain **179 public theorems**. Exactly 80 of those theorems reference an archive definition through their type or proof. Of those, `curve_four_inequalities_from_upper` uses the literal $\rho(2,1)$ in a scalar inequality with a free $\kappa$. I count it as a helper for the proposed curve bounds. This gives **79 direct and 100 helper** verdicts. A numerical claim specifically about the value of the archive function, such as `curve_rho_value`, earns direct credit at that scope. [Gate-A v3 criteria](../../tools/spec_integrity_checklist.md#L20-L44) · [The two terminal signatures](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1075-L1095)

## Custody, toolchain and census

The original TAR is **346,624 bytes**, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Before and after the audit, each of its 41 distinct regular members was byte-identical to the extracted source and to its blob at the pin. All 41 tracked archive paths and all 41 extracted Lean paths matched the TAR member set. The extraction tree also contained one pre-existing ignored runtime cache file outside that set. The three compiled source copies matched the working and pinned candidate bytes. Fresh builds of the four imported archive modules used separate scratch storage. All four copied sources and their hash stamps matched the archive. *Archive compilation and source stamps* *(private archive)*

| Candidate | Lines | Bytes | Source SHA-256, before and after |
|---|---:|---:|---|
| [W9-01](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean) | 700 | 28,155 | `788fab43e22e4cbf326468821db7b57fec0fb3de850e10274a89be0abcbd4e9e` |
| [W9-02](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean) | 935 | 37,957 | `dc400f02c78b6c6cf35611a397a09cdb5be206512106e8d72e91e8d9ed3cbb6d` |
| [W9-03](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean) | 1,181 | 49,758 | `f5d8fc86553db04ef5b98990654b87e75bd7b55930e91e360df34f43ea1513e7` |

| Imported archive source and tested placeholder | Source SHA-256 | Detected by both checks |
|---|---|---|
| [SharpMordellConjecture.statement](../../statements_only/statements_only/SharpMordellConjecture.lean#L785) | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` | `sorryAx` |
| [SzpiroConjectureSharp.statement](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L249-L253) | `b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9` | `sorryAx` |
| [AbcInequalityRationals.statement](../../statements_only/statements_only/AbcInequalityRationals.lean#L46-L49) | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` | `sorryAx` |
| [BogomolovMiyaokaYau.statement](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L320-L329) | `260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70` | `sorryAx` |

All 8,908 Mathlib and companion-package objects in the isolated eight-package search path matched the successful pinned build receipts by SHA-256. The compiler reported Lean `4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The Mathlib checkout and dependency manifest gave `v4.34.1`, commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. The toolkit SHA-256 was `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9`. Each candidate ran through `python3 tools/lean_4341_toolkit.py compile <file> --timeout 240`, with its own output directory and the freshly built archive imports. The replay command was `leanchecker -v <module>` against the exact object hashed below. All three candidates set a finite 1,600,000-heartbeat limit. Times are elapsed seconds for the individual candidate phases. The separate archive builds took 28.72 s for Sharp Mordell, 27.07 s for sharp Szpiro, 3.90 s for rational abc and 4.80 s for BMY. *Compilation, replay and scan* *(private archive)*

| Candidate | Public + private source theorems | Kernel theorems / stored declarations | Compile / replay / scan (s) | Replayed object SHA-256 |
|---|---:|---:|---:|---|
| W9-01 | 40 + 8 | 69 / 84 | 6.182 / 5.275 / 8.320 | `b53c85a755d18651541c3604e1a7922cd0981058ae7922efdfe0dd1c90b1fae9` |
| W9-02 | 58 + 1 | 132 / 141 | 6.533 / 4.949 / 5.901 | `85c37054df223f8e75aa3bfbae479a52f50dc0ed886d248441e00f966dc985b1` |
| W9-03 | 81 + 11 | 148 / 173 | 35.841 / 5.187 / 7.431 | `699e4626654dae1c8e4814adc99becb20d5aca9b74f4836999733ba628bd8d41` |
| **Batch** | **179 + 20** | **349 / 398** | **All nine exits 0** | **0 candidate errors, 0 warnings** |

The scanner checked module ownership, enumerated stored names, collected axioms at **every** root, and followed transitive references through types and bodies. It found **0** uses of `sorryAx`, **0** custom axioms and **0** paths to any archive `.statement`. The only axioms in candidate dependency closures were `propext`, `Classical.choice` and `Quot.sound`. A separate Lean program enumerated the compiled constant records, issued a genuine `#print axioms` for each kernel name, and matched all **398/398** axiom sets by name. All **179/179** in-source public prints agreed as well. The stored records had zero axiom declarations and zero `isUnsafe` or `isPartial` flags. The four imported placeholders were detected **4/4** both ways. In a planted test, a private theorem used the real BMY placeholder and a public theorem used the private one. Kernel replay accepted the object. The audit exited 1, flagged both roots for `sorryAx` and identified `BogomolovMiyaokaYau.statement`. *Scanner and controls* *(private archive)*

The live `git ls-files 'attacks/lean_direct/*.lean'` inventory agreed with the pinned tree at audit start. A separate index loaded from the pin reproduced it. Every one of the 57 old source blobs matched Audit #15 at `5132527e65c85e5d52dc0b991eeb6a24890099c6`. For every one of the 60 paths I matched the source SHA-256 to its per-module compile, replay and axiom receipt, then summed its stored count. Both newline count and physical `splitlines` count agreed on the complete corpus. The older 57 receipts contribute 45,879 lines and 6,897 stored declarations. The three new candidates were recompiled for this batch. The 60-row manifest has SHA-256 `73cab8519bf38ec98b76d2e4de3b9bdf697c669348956826f312cf3c591a4dcd` when each row contains the repository-relative path, physical line count, stored count and lowercase source SHA-256 separated by tabs, sorted by path, UTF-8 encoded, with a newline after each row. [Prior source and receipt inventory](../wave-08/gateb_lean_audit_w8_part2_astra.md#L35-L45)

## W9-01 · Pluriforms and carrier losses

**[lean-direct] The archive bounds the raw sum of logarithms.** `IsPluriform` requires vanishing negative Laurent coefficients and membership in the $A$-span of products of $m$ derivatives. `IsIntegralForm` quantifies over valuation subrings restricting to the given absolute value and asks for a logarithmic-derivative witness in the subfield generated by $A$. `HasUnitMass` bounds the fibre-summed $L^{2/m}$ integral by **at most one**. `FormsLe m A h` universally quantifies infinite- and finite-place form families with nonzero constant coefficients, the appropriate mass and integral tests, and a finite set of nonunit finite evaluations. Its conclusion is exactly
$$
\sum_{v\mid\infty}\mathrm{mult}(v)\log v(\eta_v[0])
+\sum\nolimits^{\mathrm{fin}}_{v\nmid\infty}\log v(\theta_v[0])\le h.
$$
There is **no division by $m$**. The separate `HeightWith` definition multiplies the prescribed bound by $m[E:F]$. [Four archive definitions](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L105) · [HeightWith](../../statements_only/statements_only/SharpMordellConjecture.lean#L306-L310)

`isIntegralForm_pow` reuses the same $u$ at each valuation subring. It takes **every** $k:\mathbb N$, including zero, to degree $mk$. `hasUnitMass_pow` needs $m,k>0$. It keeps $\phi$, replaces $a,b$ by $a^k,b^k$ and uses $\lVert z^k\rVert_e^{2/(mk)}=\lVert z\rVert_e^{2/m}$. Here $b^k\ne0$ in the subalgebra. Individual evaluations of $b$ use the archive’s totalized complex division. `formsLe_iff_normalized` proves `FormsLe m A (m*h)` iff **the same admissible families** satisfy the raw sum divided by $m$ at most $h$, for $m>0$. An independent Lean type assignment expanded the sum and all admissibility predicates. It compiled and replayed. Existence of a nonvanishing family and a bound for a particular curve require separate proofs. [Powers and normalization](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L553-L648)

For $m>0$ the zero series satisfies all three local predicates, yet its constant coefficient is zero. The same file proves degree-zero `IsPluriform` for one and positive-degree derivative powers when regularity is supplied. An independent audit proof gives a concrete vacuous instance. For the constant subalgebra $A=\bot$ all derivatives vanish. At positive degree every generator of the span is zero, so every archived pluriform is zero. Consequently `FormsLe m ⊥ h` holds over $\mathbb Q$ for **every** real $h$. A second replayed control gives `IsPluriform m ⊤ 1` at every degree from the derivative of $X$ over $\mathbb Q$. The two tests distinguish local form membership, admissible nonzero evaluation families, and the extra conditions on a pointed genus-2 curve. [Local controls](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L516-L552) · [Zero and the vacuity criterion](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L598-L648) · [Archive pointed-curve definition](../../statements_only/statements_only/SharpMordellConjecture.lean#L42-L51)

**[lean-helper] The carrier thresholds are sharp for the stated matrix predicates.** Given a nonarchimedean absolute value with $v(2)=1/2$, `DependentLoss` chooses a matrix after the Boolean twist, whereas `IndependentLoss` chooses one matrix for both twists. A contracted column gives $v(\det A)\le1/2$. Contracting both gives $v(\det A)\le1/4$. The two diagonal choices $(2,1),(1,2)$ and the common $(2,2)$ attain these bounds. Because the determinant must also exceed or equal $e^{-\delta}$, the exact thresholds are $\log 2$ and $2\log 2$ for every real $\delta$. The true 2-adic norm on $\mathbb Q$ instantiates both positive and negative controls. A zero determinant fails the exponential lower bound. The rational lifts multiply to the identity, the complex Gram determinant is $1/4$, and the mixed identity allows different left and right carriers. [Matrix predicates and witnesses](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L75-L154) · [Exact thresholds and rational specialization](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L157-L247) · [Lift identities](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L251-L293)

`Wave9Determinant.one_determinant_selected` uses a single nonzero number-field element $H$ with $v(H)=1$ outside $S$, the true product formula, a selected twist at each $v$, a supplied determinant split, two carrier lower bounds, an integral Gram bound and the displayed archimedean, loss and volume budgets. It yields $0\le c+2\delta+b_{\rm volume}$. `intrinsic_volume_bound` needs the uncarried $g_v\le0$ and yields $-\sum_{v\mid\infty}\mathrm{mult}(v)\log v(H)\le b_{\rm volume}$. Supplying the lattice and deriving the scalar hypotheses from it is the open comparison with the upstream `IndexLe` theorem. [Product formula and assumption list](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L297-L350) · [Intrinsic bound](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L368-L387)

`Wave9Scaling` counts the set `Fin (m+1) ⊕ Fin (m−2)`. Its sizes at $m=1,2,3,4$ are $2,3,5,7$. The semigroup generated by 2 and 5 has gaps 1 and 3. A Jacobian identity holds on $y^2=x^5-x$ at rational points. The rank formula assumes numerical Riemann–Roch and $h^1=0$. The slope calculation divides a chosen quadratic polynomial by the chosen linear rank. The outstanding geometric steps are to construct the genus-2 Laurent subalgebra and prove `IsPointedCurve`, exhibit a basis of global sections, prove geometric Riemann–Roch and the metrized Mumford identity, and bound the evaluations in `FormsLe` for this curve. [Semigroup and counts](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L394-L447) · [Degree and slope](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L449-L506) · [Dispatch targets](web_ui_prompts/prompt_w9_01_6pro_compact_indexle_and_genus2_pluriforms.md#L46-L56)

### W9-01 public theorem index

| Scope | Public exports | Source |
|---|---|---|
| [lean-helper] | `nonarch_det_bound`, `log_loss_half`, `log_loss_quarter` | [L28–72](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L28-L72) |
| [lean-helper] | `dependentLoss_iff`, `independentLoss_iff`, `strict_real_separation` | [L75–205](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L75-L205) |
| [lean-helper] | `rational_optima`, `rational_strict_separation` | [L207–249](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L207-L249) |
| [lean-helper] | `split_carrier_lifts_to_identity`, `complex_twist_gram_determinant`, `mixed_gram_determinant`, `two_log_budget_controls` | [L251–295](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L251-L295) |
| [lean-helper] | `log_product_formula_finite`, `one_determinant_selected`, `intrinsic_volume_bound` | [L297–390](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L297-L390) |
| [lean-helper] | `pole_gaps`, `genus2_index_card`, `genus2_index_card_ge_two`, `genus2_four_counts`, `degree_three_extra_direction`, `genus2_jacobian_identity`, `rank_from_rr_and_vanishing` | [L392–449](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L392-L449) |
| [lean-helper] | `leading_degree_increment`, `rank_increment`, `leading_slope_decomposition`, `quadratic_degree_linear_slope_controls`, `average_does_not_bound_maximum` | [L450–508](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L450-L508) |
| [lean-direct] | `zero_isPluriform`, `zero_isIntegralForm`, `one_isPluriform_degree_zero`, `derivative_power_isPluriform` | [L516–554](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L516-L554) |
| [lean-direct] | `isIntegralForm_pow` | [L555–564](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L555-L564) |
| [lean-helper] | `power_mass_integrand` | [L565–576](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L565-L576) |
| [lean-direct] | `zero_hasUnitMass`, `hasUnitMass_pow`, `zero_local_controls` | [L577–605](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L577-L605) |
| [lean-direct] | `formsLe_mono`, `formsLe_iff_normalized`, `formsLe_of_no_nonzero_evaluation` | [L609–649](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L609-L649) |
| [lean-helper] | `raw_linear_bound_is_not_unscaled` | [L650–655](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L650-L655) |

## W9-02 · The rational bridge and its scope

**[lean-direct] Type I works for every prime and every index, including zero.** In the archived definition, $p^{n+1}\nmid\Delta$ excludes $\Delta=0$. Together with $p^n\mid\Delta$ this gives the exact valuation $n$. Given `IsModelOf W E` and `IsTateForm W κ`, the Ogg bound $f+\#\kappa\le v_p(\Delta)+1$ is equivalent to $\#\kappa\le v_p(\Delta)+1$. In the reverse direction that inequality makes the natural subtraction exact and produces a witness for `oggValues`. The infimum is then bounded above by that witness. For type I the component count is $\max(n,1)$, and for type II it is one regardless of the discriminant. At $\Delta=0$, `PadicInt.valuation_zero` is zero, so the bound holds iff the component count is one. The singular result assumes such a Tate model exists. The all-symbol nonvanishing and unrestricted all-symbol Ogg targets remain open in the candidate. W8-06 already characterized feasibility under the same model and Tate hypotheses and proved the all-symbol bound under nonsingularity. Its sharper equivalence leaves exactly a hypothetical singular Tate form of component count greater than one as the obstruction to the unrestricted bound. [Tate and Ogg definitions](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L136-L201) · [W9-02 cases](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L30-L108) · [Earlier bound](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1614-L1653) · [Exact residual case](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1863-L1882)

**[lean-helper] The wild $I_2^*$ identity is a ring identity.** For coefficients $(4x,2y,8z,8t,32w)$ it writes $\Delta=4096\,K(y+2x^2,t+2xz,z^2+2w)$. The kernel cannot vanish modulo four when its first two arguments are odd. Consequently the displayed **integer** model is nonsingular for odd $y,t$. The theorem does not take a general `IsTateForm` over $\mathbb Z_2$ as a premise. The local budget theorems use natural-number exponents and assumed caps. In the raw estimates $(A,B,r)=(7,11,1)$ gives an excess of 4 at cap 21, and $(5,8,1)$ gives 3 under the cap 16, with $\min(3A,2B)=15$. The latter refutes an excess bound of 2 from the cap alone. If the actual conductor exponent $f$ is at least two, the proved budgets allow $f+2$ at 2 and $f+1$ at 3. The tame budget assumes both $\min(3A,2B)\le10$ and $f\ge2$. These local assumptions still have to be proved for the archive conductor on the additive locus. [Discriminant and parity](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L110-L170) · [Valuation budgets](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L623-L680)

**[lean-direct] The premise spelled `hLocal` in Lean is exactly the proposed natural-number inequality.** Write $X=|c_4|^3$, $Y=|c_6|^2$, $Z=1728|\Delta|$, $g=\gcd(X,Y)$, $(a,b,c)=(X/g,Y/g,Z/g)$, $R=\mathrm{naturalRadical}(abc)$, and $N=\mathrm{conductor}(W_{\mathbb Q})$. Then the premise is
$$gR\le 36\,|c_4|\,|c_6|\,N.$$
The factors of $R$ come from the **reduced** triple. $N$ is the archive's finprod of prime powers with exponent `sInf (oggValues E)`. The theorem takes rational abc as an explicit hypothesis, any natural $n$, an integral model with $\Delta,c_4,c_6\ne0$, and $B$ equal to the archived `sizeRoot`. Its only model restrictions besides `hLocal` are the three nonvanishing conditions. It obtains the exact first maximum of `OverRationals` at $B^{12}$. A separately replayed type check expanded the gcd, radical, conductor, constant and maximum. [Radical and abc](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L18) · [Reduced triple](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L382-L413) · [Exact bridge signature](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L570-L582) · [Archive rational conclusion](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L241-L251)

`abcTower_eq_szpiroTower` identifies both archived recursions for all heights and inputs. Whichever of $a+b=c$, $a+c=b$, $b+c=a$ holds, the signed invariant identity and gcd normalization give a positive coprime triple. Let $M=\max(X,Y,Z)$, $\varepsilon=1/(n+6)$ and $K=\mathrm{integerConstant}(n+5)$. Rational abc yields $M\le gKR^{1+\varepsilon}$. The radical premise and $|c_4||c_6|\le M^{5/6}$ imply $M^{(1-5\varepsilon)/6}\le K(36N)^{1+\varepsilon}$. The precise archived root is $B=6\bigl(K(36N)^{1+\varepsilon}\bigr)^{1/(2(1-5\varepsilon))}$ with positive denominator. `extra_six_absorption_exponent_iff` proves, for $\varepsilon<1/5$, that $6(1+\varepsilon)/(1-5\varepsilon)\le12$ iff $\varepsilon\le1/11$. With this index that is exactly $n\ge5$, so an extra factor of six inside the radical estimate cannot be absorbed by that particular argument at $n=0,\ldots,4$. [Tower and signs](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L172-L193) · [Master estimate](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L458-L535) · [Index threshold](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L704-L720)

The two nonsingular models below satisfy the actual prime-by-prime semistability premise `p ∣ Δ → p ∤ c₄`. Their gcds disprove the proposed simplification $g=1$. I independently recomputed the invariants, reduced radicals, and both sides of `hLocal`. For these models the earlier archive theorem gives $N=\mathrm{rad}(|\Delta|)$. [Two controls](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L722-L827) · [Archive conductor on this locus](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L2052-L2077)

| Integral coefficients | $(c_4,c_6,\Delta)$ | $g$ | $(a,b,c)$ | $R$ | $N$ | $gR\ \le\ 36\lvert c_4\rvert\lvert c_6\rvert N$ |
|---|---|---:|---|---:|---:|---|
| `[0,−1,1,−10,−20]` (11a1) | $(496,20008,-161051)$ | 64 | $(1906624,6255001,4348377)$ | 5,117,046 | 11 | 327,490,944 ≤ 3,929,891,328 |
| `[0,0,1,−1,1]` | $(48,-1080,-611)$ | 1,728 | $(64,675,611)$ | 18,330 | 611 | 31,674,240 ≤ 1,140,272,640 |

`elevenAOne_overRationals_conj1` is unconditional for this one curve at every $n$. Its exact maximum is 400,320,064, already at most $6^{12}$, and the prescribed $B$ is at least six. It invokes neither abc nor `hLocal`. The two exceptional-invariant results `invariant_max_of_c4_zero` and `invariant_max_of_c6_zero` identify $M=1728|\Delta|$ for any integral model satisfying the respective vanishing hypothesis. The missing general estimate is $1728|\Delta|\le B^{12}$ on the relevant minimal models. [11a1 and the exceptional identities](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L769-L786) · [First-conjunct specialization](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L830-L874)

### Semistable audit proof

**[lean-direct] Audit supplement. The semistable first-conjunct target follows from rational abc for every nonsingular integral semistable model, including $c_4=0$ and $c_6=0$.** This result uses W8-06 together with W9-02. It is a new scratch proof reproduced below, outside the 60-module census. It compiled in **16.295 s** and `leanchecker -v` replayed it in **8.068 s**. Both `semistableBridge` and `semistableConjOne` print only the three standard axioms. The committed W9-02 general theorem continues to have `hLocal` as a hypothesis. [Semistable lock](web_ui_prompts/prompt_w9_02_6pro_direct_uncond_tate_and_rational_e09_lean.md#L90-L109) · [W8-06 conductor equality](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L2071-L2077) · [W9-02 input](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L570-L582)

For $x=|c_4|$, $y=|c_6|$, $d=|\Delta|$, the invariant identity gives $g\mid1728d$. A prime dividing both $g$ and $d$ would divide $x$, contrary to semistability. Hence $g\mid1728$. With both invariants nonzero, compare prime exponents in $gR$ and $36xy\,\mathrm{rad}(d)$. At 2, $v_2(g)\le6$, and at 3, $v_3(g)\le3$. At either prime it is also bounded by $3v_p(x)$ and $2v_p(y)$. The radical contributes at most one, so $v_p(g)+v_p(R)\le2+v_p(x)+v_p(y)$ there. Away from 2 and 3, $v_p(g)=0$, and a prime of the reduced triple divides $x$, $y$ or $d$. This proves divisibility, hence the numerical bridge with the archive conductor. If either invariant vanishes, semistability and the invariant identity force $d=1$. The exceptional maximum $1728$ then fits beneath $6^{12}$. [Signed relation and reduction](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L325-L413) · [Exceptional max](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L830-L857)

### What still prevents E09-Joint

- **Rational size.** For all nonsingular globally minimal integral models with nonzero invariants, an additive-prime estimate is still needed to discharge the reduced-radical premise, or another argument must deliver the same maximum. The known wild gcd caps 21 and 16 and the conditional arithmetic budgets do not establish the required lower bounds for the actual Ogg infima. At exceptional $j$, the general globally minimal discriminant-to-conductor estimate is also outstanding. The semistable locus is covered above. [Wild caps](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L1089-L1147) · [Archive conductor](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L189-L201)
- **Rational height and Tamagawa factors.** W8-04r proves the first maximum implies `faltingsHeightInt W ≤ log B` for a nonsingular model at $B\ge1$. Here $B\ge6$. The third conjunct requires $\mathrm{tamagawaProduct}(W)\le(2k)^{2^k}B^{12/k}$ for every integer $k\ge1$, using the actual finprod of subgroup indices. A sufficient route is to prove the subgroup index is 1 at good primes and at most $\max(1,v_p(\Delta))$ at bad primes. The weaker abstract `max 4` envelope already fails for $k=8$. [Height implication](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L334-L359) · [Actual index and product](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L221-L247) · [Index-envelope transfer](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L532-L553) · [Weaker-envelope obstruction](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L848-L903)
- **Number fields.** For every $F$ of degree $d$, every natural $m$ and every nonsingular model, `OverField` requires the same upper bound for `logMinDisc`, `absoluteLogHeight (jInv W)` and `naiveCurveHeight`. It is $(6+1/(m+1))(\mathrm{logTameCond}(W)+\log|\mathrm{discr}(F)|/d)+C(d,m)$ with $C(d,m)=7\cdot2^{2^{((d+3)!)^{160}(36m+42)^2}}+72$. This calls for the local minimal-order and tame/wild estimates at the archived `minDiscOrd` and `condExp`, their global sums, and comparison of absolute $j$-height, minimal discriminant and naive height, including exceptional $j$. The signed coprime triple and the height transfer have been proved on the rational side. Field abc still has to give the three field inequalities, including the finite-support comparisons in their sums. R3 supplies the downstream sharp-to-ordinary transfer. [Field definitions](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L47-L73) · [Three sharp bounds](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L112-L128) · [Full statement](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L236-L251) · [Earlier obligations](../../wiki/pages/10-verified-building-blocks.md#b151-the-six-e09-obligations-and-the-rational-szpiro-transfer)

**The pinned dependency graph still has 33 generating strongly connected components.** A decrease to 32 requires the implication from `AbcInequalityFields.Statement` and `AbcInequalityRationals.Statement` to the full `SzpiroConjectureSharp.Statement` without additional premises. A conditional general bound, a proved locus, or a single rational conjunct does not supply that edge. [Graph and two-source condition](../../wiki/pages/08-lean-inventory.md#L49-L53) · [E09-Joint](../../wiki/pages/10-verified-building-blocks.md#b129-two-source-abc-to-sharp-szpiro)

### W9-02 public theorem index

| Scope | Public exports | Source |
|---|---|---|
| [lean-direct] | `isTateForm_typeI_disc_ne_zero`, `isTateForm_typeI_valuation` | [L30–51](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L30-L51) |
| [lean-direct] | `conductorExponent_add_component_le_iff`, `conductorExponent_add_component_le_of_component_le`, `conductorExponent_add_component_le_typeI`, `conductorExponent_add_component_le_typeII`, `singular_ogg_bound_iff_component_one` | [L52–109](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L52-L109) |
| [lean-helper] | `wildStarTwo_disc_identity`, `wildStarTwo_kernel_mod_four`, `wildStarTwo_integral_disc_ne_zero` | [L110–171](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L110-L171) |
| [lean-direct] | `abcTower_eq_szpiroTower`, `abcRationals_ordered_triple`, `abcRationals_max_triple`, `abcRationals_scaled_max_triple` | [L172–245](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L172-L245) |
| [lean-helper] | `natural_gcd_normalization` | [L246–305](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L246-L305) |
| [lean-direct] | `abcRationals_gcd_normalized_max` | [L306–324](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L306-L324) |
| [lean-helper] | `integer_abs_difference_sum_relation`, `invariant_sum_relation`, `invariant_max_natCast_int`, `invariant_max_cast`, `invariantGcd_pos` | [L325–395](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L325-L395) |
| [lean-direct] | `abcRationals_weierstrass_bound` | [L396–414](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L396-L414) |
| [lean-helper] | `invariant_factors_le_max`, `product_le_five_sixths` | [L415–457](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L415-L457) |
| [lean-direct] | `sizeRoot_master` | [L458–536](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L458-L536) |
| [lean-helper] | `epsilon_bounds` | [L537–551](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L537-L551) |
| [lean-direct] | `sizeRoot_ge_six`, `abcRationals_implies_overRationals_conj1_of_local_bridge` | [L552–625](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L552-L625) |
| [lean-helper] | `tame_cap10_budget`, `wild_two_cap21_raw`, `wild_three_cap16_raw`, `wild_two_cap21_budget`, `wild_three_cap16_budget`, `wild_two_cap_raw_sharp`, `wild_three_cap_raw_sharp`, `cap16_does_not_imply_raw_two` | [L626–681](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L626-L681) |
| [lean-direct] | `conductor_one_le`, `integerConstant_one_le`, `integerConstant_one_le_real` | [L682–703](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L682-L703) |
| [lean-helper] | `extra_six_absorption_exponent_iff`, `extra_six_index_threshold` | [L704–721](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L704-L721) |
| [lean-helper] | `elevenAOne_c4`, `elevenAOne_c6`, `elevenAOne_disc`, `elevenAOne_nonsingular`, `elevenAOne_semistable`, `elevenAOne_gcd`, `elevenAOne_gcd_ne_one`, `elevenAOne_small_height`, `elevenAOne_exact_height`, `elevenAOne_bound_of_six_le` | [L722–788](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L722-L788) |
| [lean-helper] | `semistable_does_not_force_gcd_one`, `semistableGcd1728_invariants`, `semistableGcd1728_semistable`, `semistableGcd1728_gcd` | [L789–829](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L789-L829) |
| [lean-helper] | `invariant_max_of_c4_zero`, `invariant_max_of_c6_zero` | [L830–858](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L830-L858) |
| [lean-direct] | `elevenAOne_overRationals_conj1` | [L859–875](../lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean#L859-L875) |


## W9-03 · Bogomolov–Miyaoka–Yau

**[lean-direct] Regularity and the strict gap.** Put $u=g-1$. For $g\ge2$ the archive uses $\rho=3s$ up to $3s=u$ and $\rho=2u-u^2/(3s)$ above it. The value at the join is $u$ and both derivatives are 3. The derivative on the whole real line is $3u^2/\max(u,3s)^2$. Its continuity proves $C^1$, and the nonincreasing derivative proves concavity on $[0,\infty)$. On that interval $0\le\rho\le\min(2u,3s)$. Above the join the two deficits are $u^2/(3s)$ and $(3s-u)^2/(3s)$, both positive. At $s=u$ the value is $5u/3<2u$. [Archive function](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L245) · [Branches and gap](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L22-L151) · [Derivative and concavity](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L177-L258)

**[lean-direct] Node thickness and the two infima.** At an `IsNode` the two coordinate classes lie in a proper prime ideal, and their product equals the node parameter. The parameter cannot be one. Thus every `IsThick` has positive exponent and every `Node` satisfies $1\le m_q$. This argument needs neither `NodeIdentities` nor a model or finiteness assumption. The inequality $\sum^{\rm fin}1/m_q\le\mathrm{Nat.card}(\mathrm{Node})$ in the module does have an explicit finite-node premise. The separate finiteness theorem projects the appropriate part of `NodeIdentities` at an actual model. [Node definitions](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L211-L234) · [Positivity and sum](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L316-L365) · [Finiteness](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L472-L483)

Let $M_l=\mathrm{toNat}\bigl(\min(2g-2,3\nu_l)\bigr)$, with the minimum taken in $\mathbb N\cup\{\infty\}$. Finite $\nu_l$ is attained by a local model. Applying the reciprocal estimate on that model bounds $\tau_l$ by $3\nu_l$. The genus cap is separately inserted in the real infimum defining $\tau$, so **$0\le\tau_l\le M_l$ for every $\nu_l$ at $g\ge2$**. At $\nu_l=0$, $\tau_l=0$. Without a local model, even without a genus hypothesis, $\nu_l=\top$ and $\tau_l=2g-2$. Converting $\nu_l$ to a natural before taking the minimum would lose the genus cap at top. [Two archive infima](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L238-L249) · [Attainment and caps](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L371-L468)

An independent proof tests the other top case. If a model **exists** and $\nu_l=\top$, that model has infinitely many nodes. The support of $q\mapsto1/m_q$ is the entire infinite node type because every thickness is positive. Lean's `finsum` is zero on infinite support, hence this model contributes $\rho(g,0)=0$ and $\tau_l=0$ for $g\ge2$. This is a conditional consequence of the precise definitions. Existence of such a model has not been established. It explains why replacing the no-model premise by $\nu_l=\top$ would lose information. [Reciprocal and per-model bound](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L293-L301) · [Positive thickness](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L338-L355)

**[lean-direct] Exact redundancy of I1 and I2.** For $g\ge2$, $\varepsilon\ge0$, **every** $d\in\mathbb N$ and **every real** $A$, `BoundsWith g d ε A` is equivalent to the original `ForCurves` consequent with only **finite bad support, I3 and I4**. Both sides quantify over the same number fields and base change, degree bound $[F:\mathbb Q]\le d$, genus equality, stable model, rank-indexed frames and equations defining $\kappa,\delta,\Delta,N$ occur on both sides. In particular $\kappa$ uses volume factor 2 and divisor $[E:F]$, $\delta=\mathrm{nodeSum}(f)/[E:F]$, $\Delta=\log|\mathrm{discr}\,F|$, and $N(l)=\log\mathrm{absNorm}(l)$. A separately replayed signature check formed the right side by deleting only I1 and I2 from the TAR definition. The equivalence keeps the same $\varepsilon$ and $A$. [Literal five-part consequent](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L288) · [Both implications](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L735-L769)

Put $S=\{l\mid\nu_l\ne0\}$. Under those binders the two required bounds are

$$
\begin{aligned}
\mathrm{I3}:\quad \kappa &\le (2g-2+\varepsilon)\Delta + \sum_{l\in S}(\tau_l+\varepsilon)N(l)+A,\\
\mathrm{I4}:\quad \delta &\le (4g+2+\varepsilon)\Delta + \sum_{l\in S}\left(\frac{2g+1}{g-1}\tau_l+\varepsilon\right)N(l)+A.
\end{aligned}
$$

For I3 ⇒ I1 the sum runs over $\nu_l\ne0$, where $M_l\ge1$ and $\tau_l+\varepsilon\le(1+\varepsilon)M_l$. Outside that set the coarse coefficient is zero. For I4 ⇒ I2 use $(2g+1)\tau_l/(g-1)\le4g+2$. This part works for every real $\varepsilon$. Both comparisons use the existing finite bad support and $N(l)\ge0$. The negative control at $(g,s,\varepsilon)=(2,1,-1/2)$ gives $7/6>1$, refuting the pointwise coefficient argument for negative $\varepsilon$. Whether the full equivalence fails for a negative $\varepsilon$ on an actual stable model remains unresolved by this witness. The equivalence retains the finiteness obligation and gives no computable $A$. [Coefficient estimates and sign control](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L633-L691) · [Support and reconstruction](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L693-L733) · [ComputableBounds](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L311-L327)

**[lean-direct] Choice of frame and volume.** `DegreeIdentities` is a premise. For a model and frames with positive $m,a$, it compares `detDegree` at scale 1 in one frame to scale $a$ in the other. The comparison cancels at fixed $a$, including between frames presented with different ranks since the stored `IsFrame.rank` equations identify them. For arbitrary real normalizer $D$,
$$\kappa(a)=\kappa(1)-\frac{[E:\mathbb Q]}D\,\frac{2n_2-n_1}{2}\log a.$$
The identity also holds formally at $D=0$ by totalized division. The archive takes $D=[E:F]>0$. Under `RankEq`, `IsBaseChange`, `IsModel`, the two frames and $g=\mathrm{genus}(C)\ge2$, the ranks are $g$ and $3(g-1)$. The normalized correction is then **$-[F:\mathbb Q]\,(5g-6)\log(a)/2$**. For $g=2$, $F=\mathbb Q$ and the archive scale $a=2$, this gives $\kappa(2)=\kappa(1)-2\log 2$ under those hypotheses. Frame independence and volume dependence are distinct assertions. [Archive scale and frame laws](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L162-L187) · [DegreeIdentities](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L201-L209) · [Change of frame and signed scale](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L504-L581) · [Base change and RankEq](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L591-L615)

**[lean-helper] Discriminant 277 and the nodal polynomial.** For $F(x,y)=y^2+(x^3+x^2+x+1)y+x^2+x$, the completed-square sextic is $S=x^6+2x^5+3x^4+4x^3-x^2-2x+1$. Mathlib gives $\mathrm{discr}(S)=1{,}134{,}592=2^{12}\cdot277$. The normalized model-discriminant number is 277. In characteristic 277 the double root is 22 and the residual quartic $(x+1)(x+123)(x^2-78x+12)$ is squarefree with value 153 there. Over **every** field of characteristic 277 the unique common zero of $F,F_x,F_y$ is $(22,101)$. The translated integral equation has constant $1{,}137{,}362=277\cdot4106$ with valuation one. Its tangent discriminant is $153\bmod277$, nonzero and nonsquare over the residue field. The characteristic-two gradient identity and the infinity-chart identity supply independent smoothness checks on those equations. These certify local polynomial calculations used for an ordinary nonsplit node and thickness one. The archived `IsThick` asks for specific étale chart morphisms. [Discriminant proof](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L781-L848) · [Factorization and singular point](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L851-L905) · [Local controls](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L907-L951) · [Étale definition](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L211-L225)

The normalized transvectants are tied to all coefficients of the literal sextic. The four Clebsch contractions give the raw Igusa–Clebsch tuple $(-256,5632,-611328,1134592)$. Its $I_{10}$ agrees with the sextic discriminant. Applying $(-1/4)^{1,2,3,5}$ gives $(64,352,9552,-1108)$ in weighted coordinates. An independent exact calculation differentiated the homogenized sextic in two variables and reproduced the four rational contractions and both tuples. It also recomputed the discriminant, repeated-root gcd, residual quartic gcd, tangent character, and characteristic-two gradient identity. [Coefficient contraction](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L959-L1028) · [Raw and weighted conventions](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1030-L1056)

**Formal boundary.** The one direct numerical evaluation is $\rho(2,1)=5/3$. `curve_four_inequalities_from_upper` accepts any real $\kappa\le1000$ and proves the four scalar displays at the proposed numerical choices. `curve_kappa_log_majorant` proves only $99\log 10<1000$. The module supplies no archive-typed `SmoothCurve ℚ` and `Scheme` together with the morphisms, genus proof, and `IsStable` required by `GlobalModel`. Properness, flatness, the generic-fibre pullback, geometrically reduced nodal fibres and the stability clause must be realized. Identifying the example's actual $\nu,\tau,\mathrm{nodeSum}$ and determinant metric is also outstanding. One chosen local chart would at most bound the infimum over all models. The seven-conjunct BMY statement and any cross-file implication remain open at this cut. [Model and stability conditions](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L146-L160) · [GlobalModel and statement](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L298-L327) · [Scalar inputs](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1067-L1095) · [Dispatch requirements](web_ui_prompts/prompt_w9_03_6pro_bogomolov_miyaoka_yau_audit_and_lean.md#L54-L69)

### All 81 public W9-03 theorems

Each row cites its declaration. The geometric conclusions in the preceding paragraphs set the scope of the certificate rows.

| Public theorem | Classification and checked scope | Source |
|---|---|---|
| `rho_nonneg` | [lean-direct] For g ≥ 2, s ≥ 0 gives ρ ≥ 0. | [L22](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L22) |
| `rho_le_three_mul` | [lean-direct] For g ≥ 2 and s ≥ 0, ρ ≤ 3s. The displayed nonnegativity premise is unused in this proof. | [L33](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L33) |
| `rho_le_two_mul_sub_two` | [lean-direct] The same hypotheses give the genus cap ρ ≤ 2g−2. | [L45](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L45) |
| `rho_le_min` | [lean-direct] For g ≥ 2 and s ≥ 0, ρ ≤ min(3s,2g−2). | [L54](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L54) |
| `rho_eq_three_mul` | [lean-direct] The first branch is exactly 3s whenever 3s ≤ g−1, including equality. There is no genus restriction. | [L58](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L58) |
| `rho_strict_gap` | [lean-direct] For g ≥ 2 and 3s > g−1 both comparisons are strict. The excess of 3s over ρ is (3s−g+1)²/(3s). | [L61](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L61) |
| `rho_mono` | [lean-direct] MonotoneOn on [0,∞) for g ≥ 2, including pairs on opposite sides of the join. | [L74](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L74) |
| `rho_min_max_formula` | [lean-direct] For all real s and u = g−1 > 0, ρ = min(3s,u) + u − u²/max(u,3s). | [L91](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L91) |
| `rho_continuous` | [lean-direct] Continuity on the entire real line for g ≥ 2 follows from that denominator. | [L104](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L104) |
| `rho_continuousAt_threshold` | [lean-direct] Specializes continuity to s = (g−1)/3. | [L118](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L118) |
| `rho_continuousOn` | [lean-direct] Restricts continuity to [0,∞). | [L122](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L122) |
| `rho_at_threshold` | [lean-direct] The value at the join is g−1 for every natural g, using real subtraction. | [L126](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L126) |
| `rho_zero` | [lean-direct] At g ≥ 2, the value at s = 0 is zero. | [L130](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L130) |
| `rho_at_genus_sub_one` | [lean-direct] At s = g−1 and g ≥ 2, the value is 5(g−1)/3. | [L135](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L135) |
| `rho_at_genus_sub_one_strict` | [lean-direct] At that point the minimum is 2g−2 and ρ is strictly smaller. | [L144](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L144) |
| `rho_hasDerivAt` | [lean-direct] At g ≥ 2 the derivative exists for every real s and equals 3(g−1)²/max(g−1,3s)². Both one-sided derivatives at the join are 3. | [L177](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L177) |
| `rho_deriv` | [lean-direct] Identifies Mathlib’s deriv with that explicit formula everywhere for g ≥ 2. | [L226](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L226) |
| `rho_C1` | [lean-direct] ContDiff ℝ 1 holds on ℝ for g ≥ 2. | [L230](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L230) |
| `rho_concave` | [lean-direct] ConcaveOn on [0,∞) follows from the nonincreasing derivative. The linear first branch precludes strict concavity on the whole interval. | [L246](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L246) |
| `tau_nonneg` | [lean-direct] For genus ≥ 2 every member of the defining nonempty real infimum is nonnegative. | [L277](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L277) |
| `tau_le_two_mul_sub_two` | [lean-direct] For genus ≥ 2, τ ≤ 2g−2 since the inserted cap is always a member, including when no local model exists. | [L285](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L285) |
| `tau_le_model` | [lean-direct] An actual local IsModel gives one upper bound via its reciprocal-thickness finsum. This gives no attainment assertion for τ. | [L293](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L293) |
| `nodeRing_xy` | [lean-direct] In the actual quotient NodeRing(b), the coordinate product equals the image of b. | [L316](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L316) |
| `not_isNode_one` | [lean-direct] An IsNode chart at parameter 1 would put both coordinates, hence 1, in a proper prime ideal. | [L324](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L324) |
| `isThick_pos` | [lean-direct] A witness for thickness m rules out m = 0 because π⁰ = 1. | [L338](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L338) |
| `node_thickness_pos` | [lean-direct] Every archived Node has 1 ≤ q.1.2 for any prime ideal P. This needs no NodeIdentities or IsModel premise. | [L347](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L347) |
| `node_reciprocal_le_one` | [lean-direct] For each node, the real reciprocal 1/m is at most one. | [L351](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L351) |
| `node_reciprocal_sum_le_card` | [lean-direct] Assuming Finite (Node f P), the real finsum is at most the ordinary cardinality. | [L357](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L357) |
| `nu_attained_of_ne_top` | [lean-direct] When ν is finite, successive discrete infima yield a local model whose ENat node cardinality equals ν. | [L371](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L371) |
| `tau_le_three_mul_nu` | [lean-direct] For finite ν and genus ≥ 2, use an attaining model to obtain τ ≤ 3ν.toNat. | [L382](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L382) |
| `tau_le_cap_nu` | [lean-direct] For every ν at genus ≥ 2, take the minimum in ℕ∞ before converting to ℕ and ℝ. At top the finite genus cap survives. | [L399](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L399) |
| `cap_pos_of_nu_ne_zero` | [lean-direct] For genus ≥ 2 the natural cap is at least 1 wherever ν ≠ 0, including ν = ⊤. | [L423](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L423) |
| `tau_eq_zero_of_nu_eq_zero` | [lean-direct] The cap and nonnegativity squeeze τ to zero when ν = 0 and genus ≥ 2. | [L443](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L443) |
| `nu_eq_top_of_no_model` | [lean-direct] Absence of a local IsModel forces ν = ⊤, with no lower genus premise. | [L449](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L449) |
| `tau_eq_cap_of_no_model` | [lean-direct] Under that same absence hypothesis only the inserted cap survives, so τ = 2g−2. The premise is stronger than ν = ⊤. | [L456](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L456) |
| `node_finite_of_NodeIdentities` | [lean-direct] Assumes the archive’s NodeIdentities and IsModel. One fixed-prime node set injects into the finite sigma type. | [L472](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L472) |
| `detDegree_scale_to_one` | [lean-direct] Projects the last clause of DegreeIdentities for a genuine model, positive m and scale a, and two frames with common rank. | [L504](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L504) |
| `detDegree_frame_independent` | [lean-direct] At fixed positive scale, two frames have equal determinant degrees. Their ranks agree via IsFrame.rank. | [L514](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L514) |
| `kappa_frame_independent` | [lean-direct] The normalized difference for m = 2 and m = 1 agrees for any two frame pairs and any real divisor D. | [L528](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L528) |
| `kappa_scale` | [lean-direct] At a > 0 the correction to κ(1) is −([E:ℚ]/D)((2n₂−n₁)/2) log a. | [L546](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L546) |
| `kappa_scale_genus` | [lean-direct] With g ≥ 2 and both ranks supplied, the coefficient (2n₂−n₁)/2 becomes (5g−6)/2. | [L563](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L563) |
| `kappa_scale_of_RankEq` | [lean-direct] DegreeIdentities, RankEq, IsBaseChange, IsModel and frames yield κ(a) = κ(1) − [F:ℚ] · ((5g−6)/2) log a at the archive divisor [E:F]. | [L591](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L591) |
| `tau_delta_coefficient_le` | [lean-direct] At g ≥ 2, ((2g+1)/(g−1))τ ≤ 4g+2. | [L633](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L633) |
| `log_absNorm_nonneg` | [lean-helper] Mathlib’s height-one prime norm exceeds 1, so its real logarithm is nonnegative. | [L645](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L645) |
| `inequality_two_of_four` | [lean-direct] For genus ≥ 2, I4 implies I2 for every real ε with finite bad support and N(l) ≥ 0. The argument bounds only the coefficient multiplying N(l). | [L650](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L650) |
| `negative_epsilon_pointwise_counterexample` | [lean-direct] At g = 2, s = 1 and ε = −1/2, ρ+ε = 7/6 exceeds (1+ε) times the cap, giving 7/6 > 1. This tests the scalar comparison. | [L675](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L675) |
| `inequalities_12_of_34` | [lean-direct] At g ≥ 2 and ε ≥ 0, finite bad support and nonnegative weights let I3 and I4 imply I1 and I2 at identical parameters. | [L680](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L680) |
| `boundsWith_iff_sharp` | [lean-direct] For g ≥ 2, ε ≥ 0 and the same d, A, the archive predicate is equivalent to finite bad support together with I3 and I4 under the original universal binders. | [L735](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L735) |
| `curve_discriminant` | [lean-helper] The Mathlib discriminant of the monic rational sextic is 1,134,592, by a resultant recursion with its derivative. | [L834](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L834) |
| `curve_discriminant_factorization` | [lean-helper] 1,134,592 = 2¹² · 277 over ℤ. | [L846](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L846) |
| `curve_bad_prime` | [lean-helper] 277 is prime. | [L848](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L848) |
| `curve_complete_square` | [lean-helper] Over every commutative ring, Fᵧ²−4F equals the displayed sextic D(x). | [L862](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L862) |
| `curve_derivative_relation` | [lean-helper] Over every commutative ring, 2h′Fᵧ−4Fₓ equals D′(x), with h = x³+x²+x+1. | [L866](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L866) |
| `curve_mod277_factor` | [lean-helper] In characteristic 277, D(x) = (x−22)²(x+1)(x+123)(x²−78x+12). | [L870](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L870) |
| `curve_mod277_bezout` | [lean-helper] An explicit polynomial combination of D and D′ is x−22 in characteristic 277. | [L875](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L875) |
| `curve_node_location` | [lean-helper] Over every field of characteristic 277, F = Fₓ = Fᵧ = 0 iff (x,y) = (22,101). Both directions are proved. | [L881](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L881) |
| `curve_node_translation` | [lean-helper] The integer expansion at that lift has constant 1,137,362, linear coefficients 151,242 and 11,357, and quadratic part 6768x²+1497xy+y². | [L907](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L907) |
| `curve_node_thickness_control` | [lean-helper] The translated constant is divisible by 277 exactly once. The conclusion is integer divisibility. | [L912](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L912) |
| `curve_node_tangent_nondegenerate` | [lean-helper] The quadratic tangent discriminant is the nonzero residue 153 in ℤ/277. | [L915](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L915) |
| `curve_char2_gradient` | [lean-helper] In characteristic two the displayed linear combination of Fₓ² and Fᵧ equals one. | [L918](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L918) |
| `curve_char2_no_singular` | [lean-helper] Over any field of characteristic two the two affine partials have no common zero, even off the curve. | [L923](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L923) |
| `curve_infinity_gradient` | [lean-helper] The algebraic identity (2v+1)²−4(v²+v)=1 controls the infinity-chart equation in every characteristic. | [L929](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L929) |
| `curve_discriminant_negative_control` | [lean-helper] The literal arithmetic test gives 1,134,592 / 2¹² = 277 and excludes 169. The earlier resultant theorem identifies its numerator. | [L932](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L932) |
| `curve_quartic_squarefree_certificate` | [lean-helper] An explicit Bézout identity between the residual quartic G and G′ gives one in characteristic 277. | [L940](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L940) |
| `curve_node_not_quartic_root` | [lean-helper] G(22)=153 in ℤ/277, so the double root is disjoint from the four residual roots. | [L947](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L947) |
| `curve_nonsplit_control` | [lean-helper] 153¹³⁸ = −1 in ℤ/277. The tangent discriminant is a nonsquare over the residue field. | [L951](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L951) |
| `curve_sextic_coefficients` | [lean-helper] All coefficients of the literal rational sextic agree with the ascending table, including the zero tail. | [L972](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L972) |
| `curve_covariant_i` | [lean-helper] All five coefficients of the order-four covariant (S,S)₄ agree with covI. | [L1000](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1000) |
| `curve_covariant_delta` | [lean-helper] All five coefficients of (I,I)₂ agree with covDelta. | [L1005](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1005) |
| `curve_covariant_y1` | [lean-helper] All three coefficients of (S,I)₄ agree with covY1. | [L1010](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1010) |
| `curve_covariant_y2` | [lean-helper] All three coefficients of (I,Y₁)₂ agree with covY2. | [L1015](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1015) |
| `curve_covariant_y3` | [lean-helper] All three coefficients of (I,Y₂)₂ agree with covY3. | [L1020](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1020) |
| `curve_clebsch_values` | [lean-helper] The four normalized contractions give A = 32/15, B = 7424/5625, C = −271616/140625 and D = −765433856/2373046875. | [L1030](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1030) |
| `curve_igusa_clebsch_values` | [lean-helper] The file’s explicit conversion yields (−256,5632,−611328,1134592). | [L1045](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1045) |
| `curve_I10_is_discriminant` | [lean-helper] The fourth entry of that tuple agrees with the independently computed sextic discriminant for this input. | [L1050](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1050) |
| `curve_weighted_normalization` | [lean-helper] Scaling by powers 1,2,3,5 of −1/4 gives (64,352,9552,−1108). | [L1053](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1053) |
| `curve_model_discriminant` | [lean-helper] The rational number discr(S)/2¹² is 277. The type concerns the sextic, with no minimality or stable-model witness. | [L1067](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1067) |
| `curve_model_discriminant_prime_divisors` | [lean-helper] For prime p, p divides 277 iff p = 277. | [L1071](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1071) |
| `curve_rho_value` | [lean-direct] Direct substitution into the archive function gives ρ(2,1)=5/3. | [L1075](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1075) |
| `curve_kappa_log_majorant` | [lean-helper] The scalar inequality 99 log 10 < 1000 holds. It supplies no estimate on an actual detDegree. | [L1077](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1077) |
| `curve_four_inequalities_from_upper` | [lean-helper] Given any real κ ≤ 1000, four numerical inequalities follow using ρ(2,1). Their type contains neither a scheme nor BoundsWith. | [L1084](../lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean#L1084) |

## Reproducing the independent probes

The expandable Lean sources below are independent audit modules. Their names and code are included so the supplemental results can be recompiled against the requested pin. The 60-module census includes only the tracked candidate sources. Three expected-type checks independently expanded the `BoundsWith` equivalence, the reduced-radical bridge and the normalized `FormsLe` statement. Seventeen further assignments check the two expanded power interfaces, the local Tate/Ogg statements, the ring identity, tower, thresholds, two gcds, exceptional maxima and 11a1. The semistable proof imports the previously replayed W8-06 object with SHA-256 `d7bba3ef5d43cea7146e25239376174d3849f655a27bd23b52408e140c959bf6`. Its source and archive imports were checked against the pinned inputs. The semistable object's SHA-256 is `a596b577c32ae03ef3d627a2b2ba5619d479549bc68f286c7a05bc58305a8124`. Its separate complete scan covered 21 stored declarations with zero violations and zero placeholder paths. All five controls in its transitive archive import set detected `sorryAx`. To reproduce the semistable result, put the candidate, W8-06 and archive objects on the pinned Lean search path, compile `Semistable16.lean` with `lean -o Semistable16.olean Semistable16.lean`, then run `leanchecker -v Semistable16`. For `Forms16` also build `Edges16` first. [Earlier conductor result](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L2071-L2077) · *Scanner* *(private archive)*

<details>
<summary>Semistable16.lean · Semistable radical divisibility and rational first conjunct · 16.295 s compile, 8.068 s replay</summary>

```lean
import DirectArrow_W8_ZP_Skolem_And_E09Conductor
import DirectArrow_W9_UncondTate_And_RationalE09
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Audit16Semi
open DirectArrowW9
open AbcInequalityRationals.AbcStatement
open SzpiroConjectureSharp.Corollaries SzpiroConjectureSharp.Corollaries.ConductorCount

private theorem rad_pos (n : ℕ) : 0 < naturalRadical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem rad_exp (n p : ℕ) :
    (naturalRadical n).factorization p = if p ∈ n.primeFactors then 1 else 0 := by
  have h : (naturalRadical n).factorization = ∑ q ∈ n.primeFactors, Finsupp.single q 1 := by
    unfold naturalRadical
    rw [Nat.factorization_prod (fun _ hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    exact Finset.sum_congr rfl fun _ hq => (Nat.prime_of_mem_primeFactors hq).factorization
  simp [h, Finsupp.single_apply, eq_comm]

private theorem fac_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

private theorem fac_pow (a k p : ℕ) : (a^k).factorization p = k*a.factorization p := by
  simp [Nat.factorization_pow]

private theorem arithmeticBridge (x y d : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (hd : d ≠ 0)
    (hs : ∀ p, Nat.Prime p → p ∣ d → ¬p ∣ x)
    (hrel : x^3 + y^2 = 1728*d ∨ x^3 + 1728*d = y^2 ∨ y^2 + 1728*d = x^3) :
    let g := Nat.gcd (x^3) (y^2)
    g * naturalRadical ((x^3/g)*(y^2/g)*(1728*d/g)) ≤ 36*x*y*naturalRadical d := by
  intro g
  let t := (x^3/g)*(y^2/g)*(1728*d/g)
  change g*naturalRadical t ≤ _
  have gx : g ∣ x^3 := Nat.gcd_dvd_left _ _
  have gy : g ∣ y^2 := Nat.gcd_dvd_right _ _
  have gd : g ∣ 1728*d := by
    rcases hrel with h|h|h
    · rw [← h]; exact dvd_add gx gy
    · apply (Nat.dvd_add_iff_right gx).mpr
      simpa only [h] using gy
    · apply (Nat.dvd_add_iff_right gy).mpr
      simpa only [h] using gx
  have gc : g.Coprime d := Nat.coprime_of_dvd fun p hp hpg hpd =>
    hs p hp hpd (hp.dvd_of_dvd_pow (hpg.trans gx))
  have g1728 := gc.dvd_of_dvd_mul_right gd
  have g0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (pow_pos (Nat.pos_of_ne_zero hx) _)).ne'
  have rt := rad_pos t
  have rd := rad_pos d
  have rhs : 0 < 36*x*y*naturalRadical d := by positivity
  apply Nat.le_of_dvd rhs
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero g0 rt.ne') rhs.ne').mp
  intro p
  rw [fac_mul g0 rt.ne', fac_mul (by positivity) rd.ne', fac_mul (by positivity) hy,
    fac_mul (by decide) hx, rad_exp t, rad_exp d]
  have ex := (Nat.factorization_le_iff_dvd g0 (pow_ne_zero 3 hx)).mpr gx p
  have ey := (Nat.factorization_le_iff_dvd g0 (pow_ne_zero 2 hy)).mpr gy p
  rw [fac_pow] at ex ey
  have ec := (Nat.factorization_le_iff_dvd g0 (by decide : 1728 ≠ 0)).mpr g1728 p
  by_cases p2 : p = 2
  · subst p
    have hc : (1728 : ℕ).factorization 2 = 6 := by
      rw [show (1728 : ℕ) = 2^6*3^3 by decide, fac_mul (by decide) (by decide), fac_pow, fac_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
      norm_num [Finsupp.single_apply]
    have h36 : (36 : ℕ).factorization 2 = 2 := by
      rw [show (36 : ℕ) = 2^2*3^2 by decide, fac_mul (by decide) (by decide), fac_pow, fac_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
      norm_num [Finsupp.single_apply]
    rw [hc] at ec
    rw [h36]
    split_ifs <;> omega
  by_cases p3 : p = 3
  · subst p
    have hc : (1728 : ℕ).factorization 3 = 3 := by
      rw [show (1728 : ℕ) = 2^6*3^3 by decide, fac_mul (by decide) (by decide), fac_pow, fac_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
      norm_num [Finsupp.single_apply]
    have h36 : (36 : ℕ).factorization 3 = 2 := by
      rw [show (36 : ℕ) = 2^2*3^2 by decide, fac_mul (by decide) (by decide), fac_pow, fac_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
      norm_num [Finsupp.single_apply]
    rw [hc] at ec
    rw [h36]
    split_ifs <;> omega
  have no1728 (hp : p.Prime) : ¬p ∣ 1728 := by
    rw [show (1728 : ℕ) = 2^6 * 3^3 by decide]
    intro hh
    rcases hp.dvd_mul.mp hh with a|b
    · exact p2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow a))
    · exact p3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow b))
  have ec0 : (1728 : ℕ).factorization p = 0 := by
    by_cases hp : p.Prime
    · exact (Nat.factorization_eq_zero_iff _ _).mpr (Or.inr (Or.inl (no1728 hp)))
    · exact (Nat.factorization_eq_zero_iff _ _).mpr (Or.inl hp)
  rw [ec0] at ec
  by_cases ht : p ∈ t.primeFactors
  · rw [ite_eq_left ht]
    obtain ⟨hp,hpt,_⟩ := Nat.mem_primeFactors.mp ht
    rcases hp.dvd_mul.mp hpt with hab|hc
    · rcases hp.dvd_mul.mp hab with ha|hb
      · have := hp.factorization_pos_of_dvd hx (hp.dvd_of_dvd_pow (ha.trans (Nat.div_dvd_of_dvd gx)))
        omega
      · have := hp.factorization_pos_of_dvd hy (hp.dvd_of_dvd_pow (hb.trans (Nat.div_dvd_of_dvd gy)))
        omega
    · have hpd := (hp.dvd_mul.mp (hc.trans (Nat.div_dvd_of_dvd gd))).resolve_left (no1728 hp)
      rw [ite_eq_left (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd⟩)]
      omega
  · rw [ite_eq_right ht]
    omega

private theorem asNat (W : WeierstrassCurve ℤ)
    (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬(p : ℤ) ∣ W.c₄) :
    ∀ p : ℕ, p.Prime → p ∣ W.Δ.natAbs → ¬p ∣ W.c₄.natAbs :=
  fun p hp hd hc => hs p hp (Int.natCast_dvd.mpr hd) (Int.natCast_dvd.mpr hc)

theorem semistableBridge (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (h6 : W.c₆ ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬(p : ℤ) ∣ W.c₄) :
    invariantGcd W * reducedRadical W ≤ 36 * W.c₄.natAbs * W.c₆.natAbs * conductor (W.baseChange ℚ) := by
  have h := asNat W hs
  rw [DirectArrowW8Conductor.conductor_eq_radical_of_multiplicative_bad_primes W hΔ
    (fun p => h p p.2)]
  exact arithmeticBridge _ _ _ (Int.natAbs_ne_zero.mpr h4) (Int.natAbs_ne_zero.mpr h6)
    (Int.natAbs_ne_zero.mpr hΔ) h (invariant_sum_relation W)

theorem semistableConjOne (hAbc : AbcInequalityRationals.Statement) (n : ℕ)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬(p : ℤ) ∣ W.c₄) (B : ℝ)
    (hB : B = sizeRoot (1 / ((n+5 : ℕ)+1))
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n+5))
      (conductor (W.baseChange ℚ))) :
    ((max (max (|W.c₄|^3) (W.c₆^2)) (1728*|W.Δ|) : ℤ) : ℝ) ≤ B^12 := by
  have hex (e : W.c₄ = 0 ∨ W.c₆ = 0) : W.Δ.natAbs = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hpd
    apply asNat W hs p hp hpd
    rcases e with h4|h6
    · simp [h4]
    · have he := congrArg Int.natAbs W.c_relation
      have eqn : 1728*W.Δ.natAbs = W.c₄.natAbs^3 := by simpa [h6,Int.natAbs_mul,Int.natAbs_pow] using he
      exact hp.dvd_of_dvd_pow (eqn ▸ dvd_mul_of_dvd_right hpd 1728)
  by_cases e : W.c₄ = 0 ∨ W.c₆ = 0
  · have ed := hex e
    have ed' : |W.Δ| = 1 := by rw [← Int.natCast_natAbs, ed]; rfl
    have em := e.elim (invariant_max_of_c4_zero W) (invariant_max_of_c6_zero W)
    have he := epsilon_bounds n
    have hl : 6 ≤ B := hB ▸ sizeRoot_ge_six _ _ _ he.1 he.2 (integerConstant_one_le_real _) (conductor_one_le _)
    rw [em,ed']
    calc
      _ ≤ (6 : ℝ)^12 := by norm_num
      _ ≤ B^12 := by gcongr
  · push Not at e
    exact abcRationals_implies_overRationals_conj1_of_local_bridge hAbc n W hΔ e.1 e.2
      (semistableBridge W hΔ e.1 e.2 hs) B hB
#print axioms semistableBridge
#print axioms semistableConjOne
end Audit16Semi
```

</details>

<details>
<summary>Types16.lean · Three expanded archive signatures · 4.390 s compile, 6.847 s replay</summary>

```lean
import DirectArrow_W9_BogomolovMiyaokaYau_Audit
import DirectArrow_W9_UncondTate_And_RationalE09
import Wave9_CompactIndexLe_And_Genus2Pluriforms
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Audit16Types
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve
def LastTwoWith (g d : ℕ) (ε A : ℝ) : Prop := ForCurves fun {F E} _ _ _ _ _ C C' _ f i => finrank ℚ F ≤ d → C.genus = g →
  IsStable C' f i → ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → GlobalSections C' f i 1) (ξ₂ : Fin n₂ → GlobalSections C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), IsFrame C' f i 1 ξ₁ s₁ t₁ → IsFrame C' f i 2 ξ₂ s₂ t₂ →
  κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E → δ = nodeSum f / finrank F E →
  Δ = Real.log |(discr F : ℝ)| → (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) → {l | nu C l ≠ 0}.Finite ∧
    κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A
theorem exactBounds {g d : ℕ} {ε A : ℝ} (hg : 2 ≤ g) (he : 0 ≤ ε) :
    BoundsWith g d ε A ↔ LastTwoWith g d ε A := W9Audit.boundsWith_iff_sharp hg he

open SzpiroConjectureSharp.Corollaries SzpiroConjectureSharp.Corollaries.ConductorCount
open AbcInequalityRationals.AbcStatement
theorem exactBridge (h : AbcInequalityRationals.Statement) (n : ℕ) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (h6 : W.c₆ ≠ 0) :
    let X := W.c₄.natAbs^3
    let Y := W.c₆.natAbs^2
    let Z := 1728*W.Δ.natAbs
    let g := Nat.gcd X Y
    let N := conductor (W.baseChange ℚ)
    g * naturalRadical ((X/g)*(Y/g)*(Z/g)) ≤ 36*W.c₄.natAbs*W.c₆.natAbs*N →
    ((max (max (|W.c₄|^3) (W.c₆^2)) (1728*|W.Δ|) : ℤ) : ℝ) ≤
      (sizeRoot (1 / ((n+5 : ℕ)+1)) (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n+5)) N)^12 := by
  intro X Y Z g N hl
  exact DirectArrowW9.abcRationals_implies_overRationals_conj1_of_local_bridge h n W hΔ h4 h6 hl _ rfl

open SharpMordellConjecture.Arithmetic.MilnorWood
open scoped LaurentSeries
theorem exactNormalized {F : Type} [Field F] [NumberField F] (m : ℕ) (hm : 0 < m)
    (A : Subalgebra F F⸨X⸩) (h : ℝ) :
    FormsLe m A (m*h) ↔ ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
    (∀ v, IsPluriform m A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass m A (η v) σ) →
    (∀ v, IsPluriform m A (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ IsIntegralForm m A (θ v) v.1) →
    {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
    ((∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0))) +
       ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0))) / m ≤ h :=
  Wave9Interfaces.formsLe_iff_normalized m hm A h
#print axioms exactBounds
#print axioms exactBridge
#print axioms exactNormalized
end Audit16Types
end
```

</details>

<details>
<summary>LocalTypes16.lean · Seventeen additional type checks · 25.446 s compile, 6.382 s replay</summary>

```lean
import Wave9_CompactIndexLe_And_Genus2Pluriforms
import DirectArrow_W9_UncondTate_And_RationalE09
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Audit16LocalTypes
open SharpMordellConjecture.Arithmetic.MilnorWood MeasureTheory
open scoped LaurentSeries
section
variable {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} {η : F⸨X⸩} {m k : ℕ}
example (v : AbsoluteValue F ℝ) (h : IsIntegralForm m A η v) :
    ∀ O : ValuationSubring F⸨X⸩, (∀ x, algebraMap F F⸨X⸩ x ∈ O ↔ v x ≤ 1) →
      ∃ u ∈ Subfield.closure (A : Set F⸨X⸩), O.valuation (η ^ k) ≤
        O.valuation (LaurentSeries.derivative F u / u) ^ (m*k) :=
  Wave9Interfaces.isIntegralForm_pow h k
example (σ : F →+* ℂ) (hm : 0 < m) (hk : 0 < k) (h : HasUnitMass m A η σ) :
    ∃ φ a b : A, b ≠ 0 ∧ b.1 * η^k = a.1 * LaurentSeries.derivative F φ.1 ^ (m*k) ∧
      ∫⁻ T : ℂ, ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / ((m*k : ℕ) : ℝ)) ≤ 1 :=
  Wave9Interfaces.hasUnitMass_pow hm hk h
end
open SzpiroConjectureSharp.Corollaries SzpiroConjectureSharp.Corollaries.ConductorCount
open DirectArrowW9
section
variable {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]) (W : WeierstrassCurve ℤ_[p])
example (n : ℕ) : IsTateForm W (.typeI n) → W.Δ ≠ 0 := isTateForm_typeI_disc_ne_zero W n
example (κ : KodairaSymbol) (hM : IsModelOf W E) (hT : IsTateForm W κ) :
    sInf (oggValues E) + κ.componentCount ≤ W.Δ.valuation + 1 ↔ κ.componentCount ≤ W.Δ.valuation + 1 :=
  conductorExponent_add_component_le_iff E W κ hM hT
example (n : ℕ) (hM : IsModelOf W E) (hT : IsTateForm W (.typeI n)) :
    sInf (oggValues E) + max n 1 ≤ W.Δ.valuation + 1 :=
  conductorExponent_add_component_le_typeI E W n hM hT
example (hM : IsModelOf W E) (hT : IsTateForm W .typeII) :
    sInf (oggValues E) + 1 ≤ W.Δ.valuation + 1 :=
  conductorExponent_add_component_le_typeII E W hM hT
example (κ : KodairaSymbol) (hM : IsModelOf W E) (hT : IsTateForm W κ) (h0 : W.Δ = 0) :
    sInf (oggValues E) + κ.componentCount ≤ W.Δ.valuation + 1 ↔ κ.componentCount = 1 :=
  singular_ogg_bound_iff_component_one E W κ hM hT h0
end
example {R : Type*} [CommRing R] (x y z t w : R) :
    (wildStarTwoModel x y z t w).Δ = 4096 * wildStarTwoKernel (y+2*x^2) (t+2*x*z) (z^2+2*w) :=
  wildStarTwo_disc_identity x y z t w
example (h x : ℕ) :
    AbcInequalityRationals.AbcStatement.tower h x = SzpiroConjectureSharp.AbcStatement.tower h x :=
  abcTower_eq_szpiroTower h x
example (ε : ℝ) (hε : ε < 1/5) : 6*(1+ε)/(1-5*ε) ≤ 12 ↔ ε ≤ 1/11 :=
  extra_six_absorption_exponent_iff ε hε
example (n : ℕ) : (1:ℝ)/(n+6) ≤ 1/11 ↔ 5 ≤ n := extra_six_index_threshold n
example : ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬(p : ℤ) ∣ W.c₄) ∧
    Nat.gcd (W.c₄.natAbs^3) (W.c₆.natAbs^2) ≠ 1 := semistable_does_not_force_gcd_one
example : invariantGcd elevenAOne = 64 := elevenAOne_gcd
example : invariantGcd semistableGcd1728 = 1728 := semistableGcd1728_gcd
example (W : WeierstrassCurve ℤ) (h : W.c₄ = 0) :
    max (max (|W.c₄|^3) (W.c₆^2)) (1728*|W.Δ|) = 1728*|W.Δ| := invariant_max_of_c4_zero W h
example (W : WeierstrassCurve ℤ) (h : W.c₆ = 0) :
    max (max (|W.c₄|^3) (W.c₆^2)) (1728*|W.Δ|) = 1728*|W.Δ| := invariant_max_of_c6_zero W h
example (n : ℕ) :
    ((max (max (|elevenAOne.c₄|^3) (elevenAOne.c₆^2)) (1728*|elevenAOne.Δ|) : ℤ) : ℝ)
      ≤ (sizeRoot (1 / ((n+5:ℕ)+1)) (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n+5))
          (conductor (elevenAOne.baseChange ℚ)))^12 := elevenAOne_overRationals_conj1 n _ rfl
end Audit16LocalTypes
end
```

</details>

<details>
<summary>Edges16.lean · The constant subalgebra and the two cases at infinite node count · 4.232 s compile, 6.969 s replay</summary>

```lean
import Wave9_CompactIndexLe_And_Genus2Pluriforms
import DirectArrow_W9_UncondTate_And_RationalE09
import DirectArrow_W9_BogomolovMiyaokaYau_Audit
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Audit16
open SharpMordellConjecture.Arithmetic.MilnorWood
open scoped LaurentSeries
open NumberField

theorem bottomPluriformZero {F : Type} [Field F] {m : ℕ} (hm : 0 < m) {η : F⸨X⸩}
    (hη : IsPluriform m (⊥ : Subalgebra F F⸨X⸩) η) : η = 0 := by
  classical
  let A : Subalgebra F F⸨X⸩ := ⊥
  have hd (a : A) : LaurentSeries.derivative F a.1 = 0 := by
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp a.2
    rw [← hc]
    rw [LaurentSeries.algebraMap_apply]
    simp [HahnSeries.C_apply]
  have hp (a : Fin m → A) : (∏ i, LaurentSeries.derivative F (a i).1) = 0 :=
    Finset.prod_eq_zero (i := ⟨0, hm⟩) (Finset.mem_univ _) (hd _)
  have hs : Submodule.span A
      (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro z ⟨a, rfl⟩
    change (∏ i, LaurentSeries.derivative F (a i).1) ∈ (⊥ : Submodule A F⸨X⸩)
    rw [hp]
    exact Submodule.zero_mem _
  exact (Submodule.mem_bot F⸨X⸩).mp (hs hη.2)

theorem bottomAllBounds {F : Type} [Field F] [NumberField F] (v : InfinitePlace F)
    (m : ℕ) (hm : 0 < m) (h : ℝ) : FormsLe m (⊥ : Subalgebra F F⸨X⸩) h := by
  apply Wave9Interfaces.formsLe_of_no_nonzero_evaluation _ _ v
  intro η hη
  rw [bottomPluriformZero hm hη]
  rfl

open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry
theorem tauZeroOfInfiniteNodes {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (hg : 2 ≤ C.genus)
    {X : Scheme.{0}} (f : X ⟶ Spec (.of (Local l))) (i : C.X ⟶ X) (hm : IsModel C f i)
    [Infinite (Node f (IsLocalRing.maximalIdeal _))] : tau C l = 0 := by
  let P := IsLocalRing.maximalIdeal (Local l)
  have hz (q : Node f P) : (1 / q.1.2 : ℝ) ≠ 0 := by
    have h := W9Audit.node_thickness_pos f P q
    positivity
  have hs : Function.support (fun q : Node f P => (1 / q.1.2 : ℝ)) = Set.univ :=
    Set.eq_univ_of_forall hz
  have hsum : (∑ᶠ q : Node f P, (1 / q.1.2 : ℝ)) = 0 :=
    finsum_of_infinite_support (hs ▸ Set.infinite_univ)
  have h := W9Audit.tau_le_model C l hg f i hm
  rw [hsum, W9Audit.rho_zero hg] at h
  exact le_antisymm h (W9Audit.tau_nonneg C l hg)

theorem tauAtTopWithModel {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (hg : 2 ≤ C.genus) (ht : nu C l = ⊤)
    {X : Scheme.{0}} (f : X ⟶ Spec (.of (Local l))) (i : C.X ⟶ X) (hm : IsModel C f i) :
    tau C l = 0 := by
  have hb : nu C l ≤ ENat.card (Node f (IsLocalRing.maximalIdeal _)) :=
    iInf_le_of_le X (iInf_le_of_le f (iInf_le_of_le i (iInf_le _ hm)))
  rw [ht, top_le_iff] at hb
  have := ENat.card_eq_top.mp hb
  exact tauZeroOfInfiniteNodes C l hg f i hm
#print axioms bottomAllBounds
#print axioms tauAtTopWithModel
end Audit16
```

</details>

<details>
<summary>Forms16.lean · Concrete rational controls for positive-degree pluriforms · 26.163 s compile, 7.669 s replay</summary>

```lean
import Wave9_CompactIndexLe_And_Genus2Pluriforms
import Edges16
set_option autoImplicit false
set_option maxHeartbeats 1600000
open SharpMordellConjecture.Arithmetic.MilnorWood NumberField
open scoped LaurentSeries
namespace Audit16
theorem rationalBottom (m : ℕ) (hm : 0 < m) (h : ℝ) :
    FormsLe m (⊥ : Subalgebra ℚ ℚ⸨X⸩) h :=
  bottomAllBounds (InfinitePlace.mk (algebraMap ℚ ℂ)) m hm h

theorem topOne (m : ℕ) : IsPluriform m (⊤ : Subalgebra ℚ ℚ⸨X⸩) 1 := by
  let x : (⊤ : Subalgebra ℚ ℚ⸨X⸩) := ⟨HahnSeries.single 1 1, trivial⟩
  have hd : LaurentSeries.derivative ℚ x.1 = 1 := by
    simp [x, HahnSeries.single_zero_one]
  have h := Wave9Interfaces.derivative_power_isPluriform m _ x (by
    intro n hn
    simp [hd, ne_of_lt hn])
  simpa [hd] using h
#print axioms rationalBottom
#print axioms topOne
end Audit16
```

</details>

<details>
<summary>Print16.lean · Independent serialized declaration inventory and axiom prints · 28.122 s compile, 7.350 s replay</summary>

```lean
import Wave9_CompactIndexLe_And_Genus2Pluriforms
import DirectArrow_W9_UncondTate_And_RationalE09
import DirectArrow_W9_BogomolovMiyaokaYau_Audit
import Lean
open Lean Elab Command
set_option maxHeartbeats 1600000
run_cmd do
  let env := (← getEnv).setExporting false
  let mods := [`Wave9_CompactIndexLe_And_Genus2Pluriforms, `DirectArrow_W9_UncondTate_And_RationalE09, `DirectArrow_W9_BogomolovMiyaokaYau_Audit]
  let archives := [`SharpMordellConjecture, `SzpiroConjectureSharp, `AbcInequalityRationals, `BogomolovMiyaokaYau]
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no module {m}"
    let data := env.header.moduleData[i.toNat]!
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial || (ci matches .axiomInfo _) then
        IO.println s!"FLAGS {m} {ci.name} unsafe={ci.isUnsafe} partial={ci.isPartial} axiom={ci matches .axiomInfo _}"
      elabCommand (← `(command| #print axioms $(mkCIdent ci.name):ident))
      let mut stack := #[ci.name]
      let mut seen : Std.HashSet Name := {}
      let mut endpoints : Std.HashSet Name := {}
      while let some n := stack.back? do
        stack := stack.pop
        unless seen.contains n do
          seen := seen.insert n
          if let some j := env.getModuleIdxFor? n then
            let owner := env.header.moduleNames[j.toNat]!
            if archives.contains owner then endpoints := endpoints.insert n
            else if mods.contains owner then
              let some c := env.checked.get.find? n | throwError "missing {n}"
              if !ci.isUnsafe && c.isUnsafe then throwError "safe root {ci.name} reaches unsafe {n}"
              stack := stack ++ c.getUsedConstantsAsSet.toArray
      unless endpoints.isEmpty do IO.println s!"ARCHIVE {ci.name} {endpoints.toArray}"
    let extras := data.extraConstNames.filter fun n => (env.checked.get.find? n).isSome && !(data.constNames.contains n)
    unless extras.isEmpty do throwError "uncounted declarations {extras}"
    IO.println s!"CHECKED {m} {data.constants.size}"
#print axioms SharpMordellConjecture.statement
#print axioms SzpiroConjectureSharp.statement
#print axioms AbcInequalityRationals.statement
#print axioms BogomolovMiyaokaYau.statement
```

</details>


## Wiki validation and closing custody

The single inbox submission passed `uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` with **exit 0 and 0 broken internal links**. The curator lock was absent before submission, before validation and at completion. The validator reported 19 pages, 41 Lean inventory rows, 75 valid ledger/archive pairs and 7 pending submissions. All ten attack checks, the arithmetic framework and the B13 SymPy certificate passed. The inbox entry has SHA-256 `9c0e82907d1546377f96984cc035ad763779e2d15ae88c582fe2ae3587ba8c04`. *Submitted finding* *(private archive)*

The closing read compared the original TAR, the working tree and pinned Git blobs again. All **41/41 members** and **3/3 candidate sources** retained their opening bytes and SHA-256 values. The shared branch advanced to `b9b2dd09c0d98ed37c30b330645f61d0ac0e0ede`. Its archive, all 60 Lean candidate paths and blobs, the toolkit and the wiki validator match the audit pin `02c5b21df381a1e414abd9d40aa6cc1dce045089`.
