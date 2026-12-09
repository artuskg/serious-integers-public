# Wave 4 Lean verification · W4-05, W4-06 and W4-07

**All three unchanged blueprints compiled. All 94 source theorems passed a separate transitive axiom check.** W4-05 proves a cubic degree obstruction under explicit nonvanishing and divisibility hypotheses. W4-06 proves a sharp obstruction to reducing the slope of a numerical height bound. W4-07 proves the odd-lift obstruction and a counterexample for upper semicontinuity. The Fermat-quartic bound over number fields, the geometric quotient counterexamples and the application of Qin–Tian are arguments in the companion reports.

## Compilation and axiom evidence

[computed] The audit used source revision `dd91638bdae5f3707faaae33960ee537fa69dbe3`. Every listed input matched its Git blob and scratch copy byte for byte. Lean 4.34.1 for arm64 macOS reported compiler commit `5045d0056413266e57c625dcd7c365b10e377c52`. The Wave 3 Mathlib cache and its source checkout both identified revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The scratch Lake project declares this dependency. Its compiler search path contains the fresh project objects and a view of the eight Mathlib and dependency namespaces from that cache, in addition to Lean's release libraries.

| Blueprint | Source theorems | Definitions | Exit | Errors | Warnings | Fresh .olean bytes | Source SHA-256 |
|---|---:|---:|---:|---:|---:|---:|---|
| W4-05 · AsymmetricMovingCubic | 27 | 8 | 0 | 0 | 0 | 118,272 | `604c5a7b319a5d42c7ef1eafd0102720cfe1e3408b1ecd9de79dabaad35cc31a` |
| W4-06 · SubspaceCoverEngine | 39 | 12 | 0 | 0 | 0 | 10,048 | `f607452006d587898d0bfe574a25eb6c70952ee2fcb3d25a0b2976e615a406bc` |
| W4-07 · KobayashiOrbifoldDescent | 28 | 5 | 0 | 0 | 0 | 65,248 | `ef28fa704790fd9234f8c391a4a1f0158135f545a4a5e0b6e4bc1461f579aa6b` |

Each source begins with `import Mathlib`. All three supplied setup files select the module by name and set `isModule` to true, with empty artifact overrides, options, plugins and dynamic libraries. For each module name `M`, the pinned binary ran this command from the scratch project.

```sh
LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/pinned-deps" \
  lean -j2 --setup="$M.setup.json" -o ".lake/build/lib/lean/$M.olean" "$M.lean"
```

W4-05 emitted no output. The nine axiom lists in W4-06 and four in W4-07 are informational output from commands inside the source. The captured compiler streams and exit receipts are `logs/unchanged-w4-05.log` through `logs/unchanged-w4-07.log` and their JSON siblings. All three post-build source hashes still match the table.

| Collected companion | SHA-256 | What it records |
|---|---|---|
| `AsymmetricMovingCubic.setup.json` | `1775abb1cb89a1e7663d4d197158f90e71dde92c1962a4ed8fd50e022675b1f6` | Module setup used unchanged |
| `AsymmetricMovingCubic.validation.json` | `571d0aac59ff1356bfea11b0dfabd59d1ab6856257ef8a97f6b7d42cd86412cf` | Earlier Linux exit 0, matching source digest and 27 theorems |
| `SubspaceCoverEngine.setup.json` | `11ea4ce9d374befbf34d88cd8cc68e8a687272ec6f2c13d87a703d5c095446ae` | Module setup used unchanged |
| `KobayashiOrbifoldDescent.setup.json` | `85b9743a3f779f31b96ecb0fd8424ed16d8f08d3a3535c7a100c120aa62de0a6` | Module setup used unchanged |
| `KobayashiOrbifoldDescent.build.log` | `64db8887d63cda4bea607d454dc3ce77fa590e25596e2116d9f5c9728d70b091` | Earlier Linux exit 0, matching source and setup digests, four printed axiom lists |

[computed] The separate `AllAxioms.lean` driver imported the fresh objects and issued one `#print axioms` for every source theorem or lemma in source order. All 94 declarations use the `theorem` keyword. W4-06 declares its theorems privately in module mode. Its driver uses `import all SubspaceCoverEngine` and Lean prints their `_private.SubspaceCoverEngine.0.` prefix. A preliminary driver exited 1 at line 2, column 7 because `import all` requires a `module` header. Adding the header to the driver produced exit 0, zero errors and zero warnings. The complete 94-result transcript is `logs/all-axioms.log`, SHA-256 `528e140450d996083af670e742d49160a621bb22d592d67c3a895a13b1777e91`.

| Blueprint | Axiom-free theorems | Theorems using propext | Using Classical.choice | Using Quot.sound | Distinct axioms | sorryAx / custom |
|---|---:|---:|---:|---:|---:|---:|
| W4-05 | 3 | 24 | 11 | 21 | 3 | 0 / 0 |
| W4-06 | 0 | 39 | 33 | 36 | 3 | 0 / 0 |
| W4-07 | 1 | 27 | 27 | 27 | 3 | 0 / 0 |
| All | 4 | 90 | 71 | 84 | 3 | 0 / 0 |

[computed] An independent read of Lean's compiled module data recovered the same 94 theorem names, 25 definitions and 50 compiler-generated proof or equation lemmas (19, 24 and 7 respectively by blueprint). All **169** constants were checked under their exact kernel names. The 94 transitive sets agreed with the separate transcript. Every additional set was also a subset of the same three standard axioms. Using exact kernel names matters for generated equation lemmas because a source-level spelling can synthesize a new local equation. The supplemental evidence is in `logs/compiled-axioms.log`. The import inventory found only the three blueprints, Lean's release libraries, Mathlib and its dependencies. It contained **zero of the 41 archive modules**. The three sources also contain zero proof admissions and zero custom axiom declarations. Together the checked dependencies and import closure certify zero hidden use of an archived `sorry` endpoint.

The following tables cover every authored declaration. Lines refer to the specified blueprint at the SHA-256 above. Definitions are marked `def`. The axiom counts encode the exact sets observed here. **0** means the empty set, **1** means `propext`, **2** means `propext` and `Quot.sound`, and **3** adds `Classical.choice`. The additional scratch examples cited below are outside the 94-theorem count.

## W4-05 · AsymmetricMovingCubic

[derived] For a finite support, Lean constructs the cleared numerator $N(T)$ and proves $3h\le\deg N\le\sum_i r_i d_i$ from $N\ne0$, $f^h\mid N$, $\deg f=3$ and the indicated degree bounds. A separate Lean check set all coefficients to zero and obtained $N=0$ and $f^h\mid N$ for every $h$. Another used one variable, one monomial of exponent $h$, coefficient 1, $P=f$ and $Q=1$ to obtain $N=f^h$. For a cubic and $d=3$ this attains both bounds. The polynomial theorem applies even to reducible cubics. Galois conjugacy, separability, nonzero denominators and contact inferred from analytic or Taylor data require the separate hypotheses appropriate to those applications.

[read] The two twelfth-power restrictions factor as $f^{13}x^{12}$ and $f^{13}H^{12}$. Exact contact 13 at the intended roots additionally uses cofactor nonvanishing and the denominator analysis. The theorems named for degrees 51 and 63 are closed natural-number calculations. Primitive gcds, cancellation at infinity, actual reduced carrier degrees, Halley orbit error bounds and the transition to reduced rational approximants are worked out in `W4_05_Asymmetric_Halley_Roth_Report.md`, §§C.1–C.5. Its Voutier exponent $2.4321$ for $\sqrt[3]2$, Bugeaud–Győry exponent $3-1/(2^{26}3^{54})$ for the plastic root, Padé rows, and the Roth $(6,5)$ parameter analysis are outside the compiled theorem set. The formal result concerns exact contact on a rational orbit. Independently selected approximations and a one-point effective Roth theorem remain outside its scope. [Cubic brief](web_ui_prompts/prompt_w4_05_pro_cont_asymmetric_halley_roth.md) · [Archived Roth threshold](../../statements_only/statements_only/EffectiveRoth.lean#L12-L20)

| Lean line | Declaration | Axioms | Formal scope |
|---:|---|---:|---|
| 31 | def `pureF` | 1 | Defines the cubic $x^3-2$ over any commutative ring. |
| 32 | def `pureP` | 1 | Defines the pure-map numerator $x^4+4x$. |
| 33 | def `pureQ` | 1 | Defines its denominator polynomial $2x^3+2$. Its value can vanish. |
| 34 | def `plasticF` | 0 | Defines the second cubic $x^3-x-1$ over the same class of rings. |
| 35 | def `plasticP` | 1 | Defines the numerator $9x^4+8x^3+18x^2+18x+1$. |
| 37 | def `plasticQ` | 1 | Defines the denominator $3x^4+18x^3+6x^2+6x+8$. |
| 39 | def `plasticH` | 1 | Defines the displacement cofactor $3x^2+9x+1$. |
| 41 | `pure_displacement` | 2 | $xQ-P=xf$ for the pure formulas. This is a denominator-cleared identity at every ring element. |
| 46 | `plastic_displacement` | 2 | $xQ-P=Hf$ for the plastic formulas, with the explicit quadratic $H$. |
| 51 | `pure_wronskian` | 2 | The displayed derivative numerators satisfy $P'Q-PQ'=2f^2$ as ring expressions. |
| 57 | `plastic_wronskian` | 2 | The corresponding plastic expression equals $138f^2$. The identity also holds when the scalar or $f(x)$ vanishes. |
| 64 | `pure_cubic_composition` | 2 | $P^3-2Q^3=f^3(x^3+2)$ for the pure map. Exact vanishing order requires checking the extra factor at the root. |
| 70 | `plastic_cubic_composition` | 2 | $P^3-PQ^2-Q^3=23 f^3(27x^3+18x^2+27x+25)$. This establishes the entire displayed numerator. |
| 77 | `auxiliary_factor` | 1 | $f(\ell f)^k=f^{k+1}\ell^k$ for arbitrary ring elements and natural $k$, including zero factors. |
| 82 | `pure_asymmetric_restriction` | 2 | $f(x)(xQ-P)^{12}=f(x)^{13}x^{12}$. This identifies the cofactor of the thirteenth power. |
| 88 | `plastic_asymmetric_restriction` | 2 | $f(x)(xQ-P)^{12}=f(x)^{13}H(x)^{12}$. The extra test for exact multiplicity is that the cofactor survives at the cubic root. |
| 95 | `pure_local_error` | 3 | For real $a^3=2$, $P(x)-aQ(x)=(x-a)^3(x+a)$. Dividing by $Q(x)$ and estimating the reduced denominator are separate steps. |
| 105 | `plastic_local_error` | 3 | For real $a^3=a+1$, $P(x)-aQ(x)=(x-a)^3((9-3a)x+8+9a-9a^2)$. The conclusion is a numerator identity. |
| 118 | def `rationalPullback` | 3 | Constructs $N=\sum_{a\in S}c_a\prod_i P_i^{a_i}Q_i^{r_i-a_i}$ in $\mathbb Q[T]$. Subtraction is in $\mathbb N$. Interpreting this as a cleared rational substitution uses $a_i\le r_i$ on the support and valid denominators. |
| 123 | `rational_pullback_degree` | 3 | With that support bound and both polynomial degrees at most $d_i$, $\operatorname{natDegree}N\le\sum_i r_i d_i$. The zero polynomial satisfies the upper bound. |
| 153 | `cubic_divisor_degree` | 3 | If $\deg f=3$, $R\ne0$ and $f^h\mid R$ in $\mathbb Q[T]$, then $3h\le\deg R$. Irreducibility and distinct conjugates are unnecessary for this implication. |
| 161 | `rational_pullback_cubic_obstruction` | 3 | Combines the previous two bounds under explicit hypotheses $N\ne0$ and $f^h\mid N$. The conversion from vanishing at one algebraic root to cubic divisibility belongs to the application. |
| 175 | `triple_contact_uniqueness` | 3 | If $\deg f=3$, $f^3\mid R$, and $\operatorname{natDegree}R\le8$, then $R=0$. Applying it to two maps requires constructing their cross numerator and proving both premises. |
| 183 | `cubic_ramification_ratio` | 2 | Natural numbers $D,r\ge2$ satisfying $3(r-1)\le2D-2$ obey $4r\le3D$. Riemann–Hurwitz supplies the assumed inequality in the geometric argument. |
| 187 | `cubic_ramification_equality` | 3 | Under the same numerical assumptions, equality $4r=3D$ forces $(D,r)=(4,3)$. This pair satisfies the premises. The lower bound on $r$ already follows from the equality and $D\ge2$. |
| 192 | `first_halley_bad_exponent` | 3 | For real $k$, $2<3k/4$ iff $8/3<k$. Applying this to an iterate requires an arithmetic estimate connecting $k$ to its error and height. |
| 195 | `second_halley_not_bad` | 3 | For real $k<3$, $9k/16<2$. The variables in this theorem are real exponents. |
| 198 | `asymmetric_balanced_scale_mismatch` | 0 | Decides the numerical mismatch $15\ne4\cdot12$. |
| 199 | `pure_pullback_degree_and_contact` | 0 | Decides $3\cdot13+12=51$ and $3\cdot13\le51$. No polynomial occurs in its statement. |
| 201 | `projective_pullback_degree_and_contact` | 0 | Decides $15+4\cdot12=63$ and $3\cdot13\le63$. Identifying 63 with an actual projective carrier degree is an additional step. |
| 205 | `balanced_factor_family` | 3 | From $3a+b=4(3c+b)$ obtains $a=4c+b$ and $24(a+3c+b)\le7(3a+12c+5b)$. Dividing to obtain a ratio requires positive contact. The all-zero tuple satisfies the theorem. |
| 211 | `factor_family_cubic_floor` | 2 | $3(a+3c+b)\le3a+12c+5b$ for all natural $a,b,c$. Geometric degrees and multiplicities do not occur. |
| 216 | `characteristic_zero_wronskian_constants` | 1 | $2$ and $138$ are nonzero in every characteristic-zero ring. The Wronskian itself can vanish at a cubic root. |
| 221 | `mahler_frobenius_derivative` | 3 | In characteristic three, the polynomial derivative of $X^3+C(a)$ is zero. |
| 229 | `mahler_hessian_square` | 1 | The displayed negative Hessian-determinant expression simplifies to $t^2y^2$ in characteristic three. Rank one requires a nonzero coefficient, while the identity also holds at $t=0$. |

## W4-06 · SubspaceCoverEngine

[derived] The sharp negative result quantifies over **every** nonnegative real radical and every real height pair satisfying the envelope. It can therefore choose $h_L=A(\lambda R+W)$, $h=mh_L$ and an arbitrarily large $R$ after the proposed intercept is fixed. This proves a limitation of the numerical data. A separate Lean check at $m=4,A=1,\lambda=3/4,W=0$ showed that the universal slope 2 fails, even though $h_L=h=0$ satisfies **both** the lift bound and slope 2 for every $R\ge0$. A second check made the height identically zero at cutoff zero and recovered `ThresholdConclusion` for an arbitrary predicate. Whether any such synthetic data occur as heights or radicals of points is an arithmetic question.

[read] In §B.5 of `w4_06_report.md`, the proposed Fermat-quartic consequence is the coarse, fixed-slope $\mathrm{AllFieldsAt}(A_4,B_4,C_4,E)$ with $M=2^{420}$, $E=2^{55}$, $A_4=3\cdot4^M$, $B_4=4^{M+1}$ and $C_4=4^{M+1}(12+9^E)$. The prose applies the archived all-degree Mordell premise to $u^4+v^4=1$, $u^4=y$, $v^4=1-y$. It needs a number-field lift of relative degree at most 16, the archive's genus/irreducibility predicate for the model, coordinate-height transport, and a normalized discriminant estimate including the wild primes. The blueprint neither constructs that lift nor instantiates the archived premise. Its nearest results are the real envelope at line 351, the scalar slope bounds at 364–383 and the inner-exponent comparison at 82–86. The comparison with $S_0$ and the resulting rational-triple inequality use the remaining prose estimates. The target slope $1+1/(t+1)$ in the archive is a different quantified bound. [Mordell model requirement](../../statements_only/statements_only/EffectiveMordellSharp.lean#L60-L66) · [All-degree Mordell premise](../../statements_only/statements_only/EffectiveMordellSharp.lean#L97-L105) · [abc target](../../statements_only/statements_only/AbcInequalityRelative.lean#L41-L58)

[read] The report's coordinate-form Subspace test, the possibility of returning the intrinsic Fermat equation as the hyperplane, and its full Relative-to-Fields and Faltings-Cosets-to-Faltings implications also use mathematics beyond these declarations. Here `singleBound` is a copied numerical expression and the coefficient comparisons act on free scalars. The original Subspace premise quantifies over number fields, frames and a nonzero point and concludes the existence of a bounded hyperplane. [Archived constant and hyperplane theorem](../../statements_only/statements_only/EffectiveSubspace.lean#L50-L68) · [Cover brief](web_ui_prompts/prompt_w4_06_pro_subspace_cover_engine.md)

| Lean line | Declaration | Axioms | Formal scope |
|---:|---|---:|---|
| 23 | def `subspaceExponent` | 1 | Defines the integer exponent $(16(r+R+1))^{3r+70}(d+1)^7(t+1)^6(\lfloor\log_2((d+1)(t+1))\rfloor+1)^7$. |
| 28 | def `singleBound` | 1 | Defines $S=2^{\mathrm{subspaceExponent}}$ locally. There are no subspaces or linear forms in this definition. |
| 31 | def `paddedSingleBound` | 1 | Defines the alternative $2^{128\,\mathrm{subspaceExponent}}$ for comparison. |
| 34 | `paddedSingleBound_eq_power` | 1 | The padded bound equals $S^{128}$ identically. This precisely measures the spurious factor $2^7$ in the exponent. |
| 40 | def `slopeOneB` | 1 | Defines $B_t=2^{2^{13}(t+2)}$. |
| 42 | def `slopeOneC` | 1 | Defines $C_t=2^{2^{2^{16}(t+2)}}$. |
| 44 | def `slopeOneE` | 1 | Defines $E_t$ by the same expression as $B_t$. |
| 46 | `slopeOneE_eq_B` | 1 | $E_t=B_t$ by definitional equality. |
| 48 | `slopeOneC_eq_two_pow_B_pow_eight` | 2 | $C_t=2^{B_t^8}$ by rewriting powers. It compares two integer functions. |
| 59 | def `fixedDegreeCore` | 1 | Defines $F(r,n)=((r+3)!)^{160}(n+2)^2$. |
| 62 | def `fixedDegreeE` | 1 | Defines the fixed-degree exponent as $2^{F(r,n)}$. |
| 64 | def `fixedDegreeC` | 1 | Defines the fixed-degree constant as $2^{2^{F(r,n)}}$. |
| 66 | `fixedDegreeC_eq_two_pow_E` | 1 | The fixed-degree constant is two to the fixed-degree exponent, by definition. |
| 69 | `rational_subspace_exponent` | 3 | Evaluates the exponent at $(r,R,d,t)=(2,3,1,0)$ as $96^{76}2^{14}$. |
| 74 | `rational_subspace_bound` | 3 | Evaluates $S_0=S(2,3,1,0)=2^{96^{76}2^{14}}$. An application to rational points requires the Subspace hypotheses. |
| 82 | `quartic_vs_subspace_exponent_budget` | 3 | Proves $2^{421}+3+2^{57}<2^{422}<96^{76}2^{14}$. The statement compares inner exponents. It contains neither the quartic coefficients $A_4,C_4$ nor a point of the quartic. |
| 88 | `slopeOneB_le_C` | 3 | $B_t\le C_t$ as natural numbers. |
| 95 | def `fieldsAllDegreeCore` | 1 | Defines $G(d,n)=((d+3)!)^{80(d+1)}(n+2)^{d+1}$. |
| 98 | def `fieldsAllDegreeC` | 1 | Defines the all-degree comparison constant as $2^{2^{2^{G(d,n)}}}$. |
| 102 | `fixedDegreeCore_le_fieldsAllDegreeCore` | 2 | For $d\ge1$, $F(d,n)\le G(d,n)$ by comparison of the two positive factors. |
| 109 | `fixedDegreeC_le_fieldsAllDegreeC` | 2 | For $d\ge1$, the fixed-degree double exponential is at most the all-degree triple exponential. |
| 119 | `slopeOne_to_fields_coefficient_envelope` | 3 | From the assumed real upper bound on $H$ and $D\ge0$, replaces $B_tD+C_tW$ by $C_t(D+W)$ with the radical term unchanged. Heights, radicals, discriminants and field identifications must be supplied. |
| 131 | `degree_power_dominates_polynomial` | 3 | For natural $d\ge C+E+1$, $C(d+1)^E<2^{(d+1)^7}$. The obstruction has an explicit admissible degree. |
| 148 | `no_uniform_polynomial_degree_envelope` | 3 | No single natural pair $C,E$ majorizes $2^{(d+1)^7}$ by $C(d+1)^E$ for all $d$. The witness degree is $C+E+1$. |
| 154 | `subspaceExponent_degree_lower` | 3 | Bounds the defined inner exponent below by $(d+1)^7$ for all natural parameters. |
| 171 | `singleBound_degree_lower` | 3 | Exponentiates that lower bound to get $2^{(d+1)^7}\le S$. |
| 175 | `singleBound_has_no_uniform_polynomial_degree_envelope` | 3 | At fixed $r,R,t$, the literal $S$ exceeds every proposed global natural-coefficient polynomial bound somewhere. |
| 185 | `singleBound_has_no_uniform_polylog_degree_envelope` | 3 | At fixed $r,R,t$, there are no natural $C,E$ bounding $S$ by $C(1+\log d)^E$ for every $d\ge1$. This limits direct comparison of thresholds, leaving open sharper arithmetic arguments. |
| 210 | def `ThresholdConclusion` | 3 | Defines the conditional $\forall x,\ B<h(x)\Rightarrow P(x)$ for an arbitrary type, height and predicate. An empty upper tail satisfies it for every $P$. |
| 214 | `thresholdConclusion_mono` | 3 | Raising a sufficient cutoff from $B$ to $B'\ge B$ preserves the conditional. |
| 221 | `scaled_threshold_mono` | 3 | With $W\ge0$, raising $B$ to $B'\ge B$ also preserves a conclusion above $B'W$. It assumes the conclusion above $BW$. |
| 231 | `normalized_discriminant_identity` | 3 | Divides the **assumed** real tower equality $L_K=qL_F+L_{\mathfrak D}$ by $nq$, for nonzero $n,q$. It does not construct a field tower. |
| 242 | `normalized_discriminant_bound` | 3 | For positive $n,q$, the same equality and $L_{\mathfrak D}\le nq(\lambda R+\omega)$ imply $L_K/(nq)\le L_F/n+\lambda R+\omega$. The different bound is an input. |
| 259 | `local_radical_different_identity` | 3 | For $n=\sum ef\ne0$, $(\sum f+\sum fa)/n=1+\sum f(a-(e-1))/n$. This is finite-sum algebra on real arrays. Prime ideals and different exponents enter only through their proposed interpretation. |
| 272 | `local_radical_different_ge_one` | 3 | With $n>0$, $f_i\ge0$ and $a_i\ge e_i-1$ on the finite set, the left side of the identity is at least one. |
| 285 | `local_tame_radical_different_eq_one` | 3 | With $n=\sum ef\ne0$ and $a_i=e_i-1$ on the set, the left side is exactly one. The tame different formula is supplied pointwise. |
| 301 | `radical_discriminant_conservation` | 3 | Rearranges the assumed scalar equation $d_K-d_F=R_F-R_K+W$ as $R_K+d_K=R_F+d_F+W$. Summing the local identities over actual primes is an extra step. |
| 306 | `radical_discriminant_cannot_decrease` | 3 | The same equation with $W\ge0$ yields $R_F+d_F\le R_K+d_K$. |
| 313 | `tame_base_change_retains_slope` | 3 | Assuming the conservation equation with $W=0$, multiplying the two equal sums by $A$ and adding $C$ preserves equality. |
| 321 | `tame_weighted_slope_identity` | 3 | Rewrites $A/e+B(1-1/e)$ as $B+(A-B)/e$ over $\mathbb R$, including Lean's totalized division at zero. |
| 324 | `tame_equal_slopes_are_fixed` | 3 | $A/e+A(1-1/e)=A$ for all real $e$. |
| 327 | `tame_weighted_slope_between` | 3 | With $A\le B$ and $e\ge1$, the weighted expression belongs to $[A,B]$. |
| 340 | `tame_weighted_slope_strictly_increases` | 3 | With $A<B$ and $e>1$, the weighted expression is strictly greater than $A$. |
| 351 | `cover_height_envelope` | 3 | From $m\ge0$, $h=m h_L$, and $h_L\le A(d_F+\lambda R+W)$ derives $h\le mA\lambda R+mA d_F+mAW$. The height identity and the entire lift bound are hypotheses on real numbers. |
| 364 | `kummer_tame_slope` | 3 | For $m\ne0$, $mA(1-1/m)=A(m-1)$. This calculates the coefficient once $1-1/m$ is supplied. |
| 368 | `kummer_tame_slope_gt_target` | 3 | For $m\ge4,A\ge1,\epsilon\le1$, this coefficient strictly exceeds $1+\epsilon$. All inputs are real scalars. |
| 375 | `fermat_mordell_slope_lower` | 3 | For real $m\ge4$ and natural $q$, $3\cdot4^q\le m^q(m-1)$. At $m=4$ this is equality. The exponent $q$ is free and the theorem contains no Fermat curve. |
| 386 | `no_uniform_smaller_slope` | 3 | If $a<s$, no fixed $c$ dominates $sr+b$ by $ar+c$ on every real $r\ge0$. For each $c$ the proof takes $r=(\lvert c-b\rvert+1)/(s-a)$. |
| 403 | `affine_envelope_comparison_iff` | 3 | Domination for every real $r\ge0$ is equivalent to $s\le a$ and $b\le c$. Evaluation at $r=0$ detects the intercept. |
| 418 | `cover_envelope_obstruction` | 3 | If $a<mA\lambda$, no constant works for **all** allowed real triples $(r,h_L,h)$. The witnesses saturate $h_L=A(\lambda r+W)$ and $h=mh_L$. They carry no arithmetic realization. |
| 434 | `bivariate_envelope_comparison_iff` | 3 | On the whole quadrant of independent nonnegative real radicals and discriminants, affine domination is equivalent to both coefficient inequalities and the intercept inequality. The necessity argument tests the axes. |

## W4-07 · KobayashiOrbifoldDescent

[derived] The file establishes the metric minimum on representatives, the polynomial square-base-change identity and the odd-lift obstruction at the origin. Its failure of zero-distance reflection becomes a theorem once a particular pair satisfies the supplied covering formula, separation assumptions and coarse zero. A separate Lean instantiation took $X=\mathbb R$, $x=0,y=1$, $\tau=\mathrm{id}$ and a **constant map to a singleton**. With $d_{\rm coarse}\equiv0$ and $d_{\rm reg}\equiv1$, every hypothesis holds, even though the latter has value 1 on the diagonal. A geometric counterexample must additionally realize the functions as the two intrinsic pseudodistances. The upper-semicontinuous spike is an explicit counterexample on $\mathbb R$ using Mathlib's actual predicate.

[read] In §§A.2–A.4 of `W4_07_K3_ADE_CY3_Report.md`, the local quotient-disc argument uses the absence of a holomorphic square root on the original disc, monodromy, and the strict distance comparison $\operatorname{arctanh}(4/21)<\operatorname{arctanh}(2/7)$. The compact example uses the genus-two curve $C:y^2=x^6-1$ and the quotient of $C\times\mathbb P^1$ by the product of the two involutions. Its twelve $A_1$ singularities, rationality, finite cover of the regular locus, marked points, zero coarse distance and positive regular distance are supplied in prose. None of these spaces or distances is instantiated in the blueprint. The compact example addresses unrestricted descent. The report leaves the arbitrary K3/Enriques ADE-complement target open.

[read] The report's Qin–Tian deduction (§§B.1–B.2) uses Corollary 5.1 on a smooth compact complex manifold in Fujiki class $\mathcal C$, with a smooth semipositive form of positive top integral and a uniform holomorphic-disc derivative bound. The first-exit argument, Cauchy estimate, cutoff form on a resolution and conclusion that the canonical class is big supply the geometric implications. Lean proves the compact minimum step and the subsequent logical implications **given** those analytic bridges. In the smooth-locus theorem the binder `Smooth x` constrains only the starting point. On a two-point space with the indiscrete topology and identically zero distance, a scratch Lean example let $\mathrm{Smooth}=\{\mathrm{true}\}$ and $\mathrm{GeneralType}=\mathrm{False}$. The smooth locus is dense, the analytic implication holds, and the unique distinct partner of the smooth point lies outside it. The report's **regular partner on each sufficiently small coordinate-sphere boundary**, the choice of Zariski topology, and the prescribed Fermat/Dwork/Calabi–Yau applications require the geometric argument. Density of starting points with a zero partner is weaker than vanishing for every pair or density of entire curves.

[read] The last theorem extracts an already present `Hyperbolic` conjunct. In the archived projective-height predicate this conjunct is an arithmetic height inequality under an analytic hypothesis. Its Ackermann constant, geometry and derivation from a special witness are absent from the propositional projection. [Projective height conclusion and constant](../../statements_only/statements_only/BombieriLangHeights.lean#L325-L337) · [Archived conjunction](../../statements_only/statements_only/BombieriLangHeights.lean#L417-L426) · [Geometric brief](web_ui_prompts/prompt_w4_07_pro_k3_ade_cy3_hyperbolic.md)

| Lean line | Declaration | Axioms | Formal scope |
|---:|---|---:|---|
| 37 | def `twoSheetDistance` | 3 | Defines $D_\tau(x,y)=\min(d(x,y),d(x,\tau y))$ on a metric space. The input is any self-map. |
| 40 | `twoSheetDistance_nonneg` | 3 | Both metric distances are nonnegative, hence so is their minimum. |
| 44 | `twoSheetDistance_self` | 3 | $D_\tau(x,x)=0$ for any self-map $\tau$. |
| 48 | `twoSheetDistance_pos` | 3 | $D_\tau(x,y)>0$ when $x\ne y$ and $x\ne\tau y$. Only metric separation is needed. |
| 53 | `twoSheetDistance_eq_zero_iff` | 3 | $D_\tau(x,y)=0$ iff $x=y$ or $x=\tau y$. It is an equality test on representatives. |
| 66 | `twoSheetDistance_symm` | 3 | An isometric involution makes the minimum symmetric. |
| 76 | `twoSheetDistance_triangle` | 3 | The triangle inequality for the minimum holds for an isometric involution. The file works on representatives throughout. |
| 104 | `regular_distance_positive_of_cover_formula` | 3 | An assumed equality of a real function $d_{\rm reg}(qx,qy)$ to the minimum at one pair, plus the two inequalities of representatives, gives strict positivity there. The covering formula is an input. |
| 113 | `coarse_zero_regular_positive` | 3 | Adds the separately assumed value $d_{\rm coarse}(qx,qy)=0$ to that positive value. The functions on the target have no metric axioms. |
| 121 | `not_zero_distance_reflection` | 3 | The supplied pair rules out universal zero-distance reflection between those two functions. No quotient, marked points or Kobayashi distances are constructed by the theorem. |
| 137 | def `uscSpike` | 3 | Defines the real indicator of $\{0\}$ with value 1 there. |
| 139 | `uscSpike_at_zero` | 3 | The concrete spike equals 1 at zero. |
| 142 | `uscSpike_off_zero` | 3 | It vanishes at each nonzero input. |
| 145 | `uscSpike_nonneg` | 3 | It is pointwise nonnegative. |
| 151 | `uscSpike_upperSemicontinuous` | 3 | Proves Mathlib's actual upper semicontinuity predicate for the spike. |
| 154 | `uscSpike_dense_zero_set` | 3 | Its zero set is the complement of the real singleton $\{0\}$ and is dense. |
| 161 | `upperSemicontinuity_does_not_force_zero_specialization` | 3 | Uses this explicit function to refute the universal implication from nonnegativity, upper semicontinuity and vanishing off zero to vanishing at zero. |
| 170 | `upperSemicontinuity_dense_zeros_not_identically_zero` | 3 | Exhibits the same upper semicontinuous nonnegative function with dense zeros and $f(0)\ne0$. Interpreting such a function as distances in a geometric family requires additional input. |
| 182 | def `a1Quotient` | 3 | Defines $q(u,v)=(u^2,v^2,uv)$ on $\mathbb C^2$, with codomain $\mathbb C^3$. |
| 185 | def `a1BaseDisc` | 3 | Defines $b(z)=(z,0,0)$ for all $z\in\mathbb C$. |
| 187 | `a1Quotient_lies_on_cone` | 3 | The image coordinates satisfy $xy=z^2$. This proves containment in the cone. |
| 192 | `a1Quotient_invariant` | 3 | $q(-p)=q(p)$ on all of $\mathbb C^2$. |
| 195 | `a1Quotient_eq_zero_iff` | 3 | The fiber over the vertex is exactly the origin. The branch and covering properties away from the origin require more. |
| 203 | `a1_branched_lift` | 3 | $q(w,0)=b(w^2)$ for every complex $w$, an explicit lift after the square substitution. Excluding an ordinary holomorphic square root uses a vanishing-order argument in the prose. |
| 207 | `odd_lift_hits_origin` | 3 | Every odd function $f:\mathbb C\to\mathbb C^2$ takes $0$ to $0$. Oddness is explicit. Holomorphy and a lifting equation are unnecessary. |
| 211 | `odd_lift_cannot_avoid_origin` | 3 | Uses $w=0$ to refute global origin avoidance for any such odd function. |
| 217 | `odd_quotient_lift_hits_vertex` | 3 | Oddness forces $q(f(0))=0$. It does not impose equivariance on an arbitrary approximating disc. |
| 227 | def `SingletonZeroClass` | 3 | Defines only the implication $d(x,y)=0\Rightarrow y=x$. A function with no zeros at $x$ satisfies it as well. No assumption requires $d(x,x)=0$. |
| 235 | `singleton_zero_class_positive_on_compact` | 3 | For a nonnegative slice $d(x,\cdot)$ with the singleton implication, continuous on compact $s$ disjoint from $x$, gives a uniform $\epsilon>0$ there. The minimizing value supplies $\epsilon$ when $s$ is nonempty. The empty case uses 1. |
| 266 | `nonbig_forces_zero_partner` | 3 | From supplied implications singleton $\Rightarrow$ bounded indicatrix $\Rightarrow$ big and $\neg\mathrm{Big}$, derives a distinct zero partner at each $x$. “Bounded indicatrix” and “big” are predicate parameters. |
| 285 | `nongeneraltype_forces_smooth_zero_partners` | 3 | Assumes smooth singleton $\Rightarrow$ general type and $\neg\mathrm{GeneralType}$. Every smooth $x$ then has a distinct zero partner $y$. The conclusion places no smoothness condition on $y$. |
| 303 | `dense_smooth_locus_gives_dense_zero_partners` | 3 | Adds density of the supplied smooth locus in an arbitrary topology and applies monotonicity of density. The theorem does not specify the Zariski topology, a sphere, or a regular partner. |
| 318 | `hyperbolic_height_conjunct` | 0 | Extracts the already-assumed proposition $\mathrm{Hyperbolic}$ from a nested conjunction. Its proof is the projection `h.2.1.2.2.2.1`. A transfer from $\mathrm{Special}$ would have to supply different premises. |

## Validation

[computed] The six independent examples in `ScopeWitnesses.lean` compiled with exit 0 and zero diagnostics. The wiki validator ran with `--math` after submission and exited 0. All nine attack checks, the arithmetic-framework check and the B13 SymPy certificate passed. It reported 17 pages, 41 inventory rows, 40 ledger/archive pairs and zero broken internal links. The compiler evidence above applies to the Lean declarations and the audit examples. The mathematical applications attributed to the companion reports have prose-level status in this review.
