# Gate-B Lean audit #6 — R7

**PASS. R7 is eligible for `[lean-direct]` at `0040f73c08da96e962c476da60fc7b1f3b2d36c2`.** The kernel checked the implication from `EffectiveSubspace.Statement` to `EffectiveRidout.Statement` with the printed Ridout constant, all its quantifiers, and its strict conclusion. The single premise supplies the height-bounded annihilator used in the contradiction. [Exported theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1648-L1656) · [Use of the premise](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L2050-L2077)

## Pinned build and replay

| Run | Exit | Result | Wall time |
|---|---:|---|---:|
| Toolkit, unchanged R7 source | 0 | 0 errors, 0 warnings | 32.477 s for R7 compilation |
| Toolkit public-theorem axiom pass | 0 | 44 distinct theorems, all standard axioms | 3.656 s |
| `leanchecker -v DirectArrow_Subspace_Ridout_Complete` | 0 | `replaying DirectArrow_Subspace_Ridout_Complete` | 22.144 s |
| Independent exact-type, stored-declaration and full `#print axioms` probes | 0 each | 132/132 declarations checked, both archived controls detected | |
| Independent boundary and complex-place probes | 0 each | Nine scratch theorems, each with only standard axioms | |

The pinned compiler reported Lean `4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The Mathlib checkout and its package build receipt both gave `d13f23b723b8a846827a245b89c10fc7d3f11612`, with `leanprover/lean4:v4.34.1` in its toolchain file. I matched all 8,908 public `.olean` files in the eight package directories on this run’s search path to successful build receipts by SHA-256, including all 8,530 Mathlib objects. The two archive objects were built afresh in an empty scratch directory. The pinned binary directory was first on `PATH` for kernel replay.

| Input | Source SHA-256 at checkout, Git blob contents and toolkit copy | Fresh `.olean` SHA-256 |
|---|---|---|
| [R7, 2,079 lines](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1-L31) | `9d592e975b1bb7d991517f6478c973245663b27c1f5f24dbbdec161365dc8bbf` | `3db16d05d850371202fa0d853697c7762452ccb5ef9c2298f520cea2c423008f` |
| [EffectiveSubspace](../../statements_only/statements_only/EffectiveSubspace.lean#L61-L75) | `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7` | `1a07347bac4b91f629e8f3a7f8d049e5af915b1c7a09c0596124cc2507262149` |
| [EffectiveRidout](../../statements_only/statements_only/EffectiveRidout.lean#L28-L53) | `ce500f6345c95ab8eecc511ab8f7e1187b9ef841be0f943d21fb9b71f4e27a2d` | `433f546e85a5dc4b105bf3521e6719b3540619e091218e58e9c2c3f8c3ed9973` |

The R7 hash above was measured before compilation and again after the audit. During the work the shared checkout advanced to `4864bab` on three unrelated Lean files. Byte comparisons against `0040f73` covered the audited sources, toolkit, checklist, prior mathematical references and wiki tooling.

## Exact interface and dependency closure

The fresh type-checking file had precisely these imports and an unapplied proof term.

```lean
import EffectiveSubspace
import EffectiveRidout
import DirectArrow_Subspace_Ridout_Complete

example : EffectiveSubspace.Statement → EffectiveRidout.Statement :=
  @effectiveSubspace_implies_effectiveRidout
```

A separate check inspected the kernel theorem record. Its universe parameter list is empty. Its type is one explicit `forallE` with the bare constant `EffectiveSubspace.Statement` as domain and the bare constant `EffectiveRidout.Statement` as codomain. The propositions are definitionally distinct. The outer proof lambda uses its bound premise. Together these checks exclude hidden implicit parameters, intervening predicates and a reflexive implication. The endpoint definitions supply the original natural-number bound, exponent, and inequalities. [Archive premise](../../statements_only/statements_only/EffectiveSubspace.lean#L50-L75) · [Archive conclusion](../../statements_only/statements_only/EffectiveRidout.lean#L28-L53)

| Declaration coverage | Count |
|---|---:|
| Source `theorem` declarations | 45, comprising 44 public and 1 private |
| Other stored theorems | 80, comprising the local number-field instance and 79 generated auxiliaries |
| All stored kernel theorems | 125 |
| Stored definitions | 7 |
| **All stored declarations** | **132, including 17 private names** |

I enumerated the target’s `Environment.header.moduleData` entry, checked the name table against `constants.map (·.name)` and verified kernel ownership for every entry. This picks up three generated congruence theorems in the `EffectiveSubspace` namespace. Eight further code-generation names in `extraConstNames` add zero kernel declarations. `Lean.collectAxioms` and a separate `#print axioms` for each of the 132 names agreed exactly. The union was `{propext, Classical.choice, Quot.sound}`. **Zero declarations contain `sorryAx`, a custom axiom, or a dependency on an archived `.statement`.**

For the last check I built dependency edges from types and values, including opaque values, via `ConstantInfo.getUsedConstantsAsSet`, and traversed them from each stored declaration. Exactly two of the 41 archive modules were loaded. Both import Mathlib and core. The package graph therefore precedes the two archives. The final theorem reaches 21 archive declarations through the candidate and archive graph, including both `Statement` types, `singleBound`, `ridoutExplicit`, `Frames`, the heights and the local product. Neither placeholder is reachable.

| Positive control | Observed transitive axioms |
|---|---|
| `EffectiveSubspace.statement` | `propext`, `sorryAx`, `Classical.choice`, `Quot.sound` |
| `EffectiveRidout.statement` | `propext`, `sorryAx`, `Classical.choice`, `Quot.sound` |

Two scratch proofs forwarding those placeholders also reached their respective forbidden names. A third applied R7 to the first contaminated proof. Its conclusion had Ridout type, while the dependency walk identified `EffectiveSubspace.statement` as its sole archived placeholder. The 134-result `#print axioms` transcript, including the two archived controls, has SHA-256 `f79f217f2a75a0ff2eec5d06f438efd815d8e172e844d062aa9a4e9d7013d81b`.

## Mathematical audit

Fix an archive input. Write $C=‖f‖_1$, $L$ for the splitting field of the rational image of $f$, $D=[L:ℚ]$, $H=\max(|x|,y)$, and $P=\prod_{\ell\in S}|x|_\ell|y|_\ell$. Negating the archived strict conclusion gives $|α-x/y|P\le y^{-2-ε}$, where $ε=1/(t+1)$. The proof introduces exactly the archived degree, irreducibility, real root, prime-set, signed numerator, positive denominator, coprimality and inclusive size hypotheses. [Ridout quantifiers](../../statements_only/statements_only/EffectiveRidout.lean#L28-L36) · [Unfolding and negation](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1648-L1667)

1. **Every infinite place receives the prescribed real root.** `exists_root_at_infinitePlace` maps the entire multiset of splitting-field roots through the representative embedding of an arbitrary $w$. Since $α$ is a root over $ℂ$, some $β_w$ maps to it. Complex conjugation also fixes that image. The implementation enumerates the roots, proves coverage, then selects an index for each place. Any zero padding of the list cannot replace that coverage proof. The infinite frame has rows $(1,-β_w),(0,1)$, and the finite frame is the coordinate basis. Both have determinant one. The multiplicities sum to $D$, counting a complex place twice. [Root lifting](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L398-L437) · [Enumeration and frames](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1668-L1744) · [Infinite product](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1773-L1827)

2. **The discriminant estimate allows a nonmonic polynomial.** Separability and the faithful action on the roots give $1\le D\le d!$. With $a$ the nonzero leading coefficient, each $γ=aβ$ satisfies a monic degree-$d$ relation over $ℤ$ and every conjugate has modulus at most $C$. Monomials with each exponent below $d$ span $L$ because their span contains 1 and its stabilizer contains every root. A rational basis selected from these integral monomials has embedding entries bounded by $C^{d^2}$. The integer change-of-basis matrix relative to the ring-of-integers basis has nonzero determinant, so its squared index is at least one. Squaring the embedding determinant bound gives $|\operatorname{disc} L|\le (D C^{d^2})^{2D}$ in the required direction. The argument permits a proper sublattice. [Root bounds and integrality](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L169-L329) · [Field degree](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L358-L396) · [Span and integral elements](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L439-L585) · [Index and determinant](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L585-L713)

3. **The finite-place product and the logarithmic cost use different weights.** `placesOverS` takes all primes over each rational prime, injectively, with disjoint fibers. At $v\mid\ell$ the norm of an integer $z$ is $|z|_\ell^{e_v f_v}$. In `prod_placesOverS_int`, $\sum_{v\mid\ell}e_v f_v=D$ gives exactly the $D$th power of the rational product. In `sum_log_absNorm_placesOverS_le`, the summand is $f_v\log\ell$ and $e_v\ge1$ gives the upper bound $D\,\mathrm{logSum}(S)$. This covers ramified primes. For $S=\varnothing$ the finite product is one and the cost is zero. The identification with `padicNorm` treats both signs of $z$. [Prime fibers](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L858-L921) · [Product](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L922-L967) · [Logarithmic sum](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L969-L1028) · [Sign](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L801-L808)

4. **Projective height uses the archive’s normalization.** Bézout’s identity gives finite sup norm one for a primitive pair. At every infinite place its sup norm is $H$, so its archive `affineHeight` is $\log H$ after division by $D$. The rotated pair $(-y,x)$ has the same height. For a nonzero scalar and vector, `affineHeight_smul` identifies the archived product with `Height.mulHeight` and applies projective invariance. For a root row, scaling the height vector $(1,1,-β)$ by $a$ gives integral coordinates, a finite-place product at most one and infinite sup norms at most $C$. Thus $0\le\mathrm{listHeight}\le\log C$. [Primitive pairs and scaling](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1102-L1177) · [Root form height](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1218-L1345) · [List bound](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1366-L1409)

5. **The loss in changing from $y$ to $H$ is paid explicitly.** The two products give the exact Subspace left side $(|α-x/y|P\,y^2/H^2)^D$. The rational product formula on the two nonzero integers gives $1\le |x|yP$. Together with the putative violation and $y^{-ε}\le1/2$, it gives $H\le2(C+1)y$. The Ridout cutoff gives $2(C+1)\le y$. Thus $\log H\le2\log y$, and keeping the $H^{-2}$ denominator gives $y^{-ε}H^{-2}\le H^{-(2+ε/2)}$. The choice $n=2t+1$ makes $1/(n+1)=ε/2$ exactly. The absolute value throughout admits negative $x$. [Finite product and height budget](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1828-L1860) · [Signed lower bound](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1881-L1941) · [Exponent transfer](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1941-L1998)

6. **The printed constant pays both strict inequalities.** For $W=1+\log C+\mathrm{logSum}(S)\ge1$, the field discriminant, form heights and prime cost fit inside $3D^2d^2 W$. `subspace_threshold_lt_ridoutExplicit` unfolds both archived natural-number constants and proves `singleBound 2 (d + 2) D (2*t + 1) * (3*D^2*d^2) < ridoutExplicit d t` for every $d\ge2$, $t\ge0$, $D\le d!$. Its private arithmetic lemma bounds the Subspace exponent by $(d+t+2)^{14d+351}$ and absorbs the multiplier with one more power of the base. This gives the strict Subspace threshold even when the inclusive Ridout cutoff holds with equality. The two local irreducibility attributes control unfolding after the comparison has been proved. [Integer comparison](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1497-L1567) · [Remaining numeric margins](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1569-L1578) · [Unfolding attributes](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1636-L1649) · [Strict threshold](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1999-L2049)

7. **The annihilator gives the contradiction.** Applied at dimension 2, with $d+2$ forms, the single supplied Subspace hypothesis gives $z\ne0$, orthogonal to $(x,y)$, of height at most $4^2(2+1)^2(1+\mathrm{listHeight})=144(1+\mathrm{listHeight})$. Because $y\ne0$, every such $z$ is a nonzero multiple of $(-y,x)$ and has height $\log H$. But $144(1+\mathrm{listHeight})\le144W<\mathrm{ridoutExplicit}(d,t)W\le\log y\le\log H$. This proves the strict Ridout inequality including its equality boundary. [Annihilator lemma](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L103-L129) · [Application and contradiction](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L2050-L2077)

The earlier cross-family proof identifies the same conjugate selection, weighted product and height contradiction. Its Python check samples the constant comparison. The present kernel proof covers all parameter values and obtains the needed discriminant and form-height bounds directly. The seven new definitions construct ideals, places, finite sets or coordinate vectors. The specification and frame predicate come from the archives. The custom-predicate witness rule and the new-interface Gate A therefore have no separate object in R7. [Mathematical comparison](../wave-02/webui_audit_w2_05_08_carbon.md#L142-L149) · [Finite numerical check](../checks/webui_audit_w2_05_08_carbon_check.py#L441-L471) · [Gate-B criteria](../../tools/spec_integrity_checklist.md#L22-L40)

## Adversarial probes

| Scratch result | What the kernel checked |
|---|---|
| `boundaryInputs` | For every real $B$, $f=X^2-2$, $α=\sqrt2$, $S=\varnothing$, $x=-1$ admit a positive integer $y$ satisfying all archived approximation input hypotheses at $(d,t)=(2,0)$, the actual printed cutoff, and $B<\log y$. The proof establishes rational irreducibility and takes an integer above the exponential of the larger cutoff. |
| `cubicComplex` | For $X^3-2$, infinite places of the splitting field exist, every one is complex with multiplicity two, and each representative maps some splitting-field root to $\sqrt[3]{2}$. The proof uses the 2-adic valuation to exclude a rational cube root. A real embedding would send three distinct roots to the unique real cube root of 2, contradicting injectivity. |
| `emptyPlaces`, `nonemptyProduct` | The place set over the empty prime set is empty for every number field. For $L=ℚ$, $S=\{2\}$, $z=-2$, the actual finite product is $1/2$. |
| `nonPrimitiveHeight` | The archived height of $(2,2)$ over $ℚ$ is zero and differs from $\log 2$. Removing coprimality breaks the naive integer-coordinate height formula. |
| `zeroFrames`, `zeroAnnihilator` | All-zero rows fail the archived `Frames` condition even for empty finite support. The zero vector annihilates $(-1,2)$ and cannot equal a nonzero multiple of $(-2,-1)$. These probes test both nondegeneracy conditions. |
| `smallestThreshold`, `smallestExponent` | At $d=D=2$, $t=0$, the natural-number comparison specializes symbolically to $48\,\mathrm{singleBound}(2,4,2,1)<\mathrm{ridoutExplicit}(2,0)$. The Ridout power is $-3$ and the Subspace correction is $1/2$. |

## Reproduction

From the repository root, the following builds both archives and the candidate in fresh scratch and replays the resulting module.

```sh
audit_dir=$(mktemp -d /tmp/gateb-r7-replay.XXXXXXXX)
export LEAN4341_WORK_DIR="$audit_dir/work" TMPDIR="$audit_dir"
python3 tools/lean_4341_toolkit.py compile \
  attacks/lean_direct/DirectArrow_Subspace_Ridout_Complete.lean \
  --out-dir "$audit_dir/build"
lean_bin=$(python3 -B -c "import runpy; print(runpy.run_path('tools/lean_4341_toolkit.py')['DEFAULT_LEAN_BIN'].parent)")
export PATH="$lean_bin:$PATH"
export LEAN_PATH="$audit_dir/build/lib:$audit_dir/work/lib:$audit_dir/work/pinned-deps"
leanchecker -v DirectArrow_Subspace_Ridout_Complete
```

This run’s scratch directory is `/tmp/gateb-r7-astra-0040f73.W8ESHjVL`. It contains `Exact.lean`, `Stored.lean` with its checked `Stored.final.log`, `PrintStored.lean`, `Edges.lean`, `Cubic.lean`, the replay log and `build/result.json`. The per-declaration results are preserved below.

## Complete declaration inventory

`P` means `propext`, `C` means `Classical.choice`, and `Q` means `Quot.sound`. Across the 132 declarations, 86 have `PCQ`, 39 have `PQ`, 6 have `P`, and 1 has `∅`. Each row has zero forbidden archive dependencies. The full kernel name is retained even for declarations generated in an archive namespace.

<details>
<summary>132 declaration names, kinds and transitive axiom sets</summary>

| Kernel name | Kind | Axioms |
|---|---|---|
| `DirectSubspaceRidout.instNumberFieldSplittingFieldRat_directArrow_Subspace_Ridout_Complete` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L46) | PCQ |
| `DirectSubspaceRidout.weighted_normalized_error` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L50) | PCQ |
| `DirectSubspaceRidout.weighted_ratio_bound` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L58) | PCQ |
| `DirectSubspaceRidout.weighted_height_bound` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L76) | PCQ |
| `DirectSubspaceRidout.exponential_budget` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L89) | PCQ |
| `DirectSubspaceRidout.doubled_parameter` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L96) | PCQ |
| `DirectSubspaceRidout.annihilator_scalar` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L103) | PCQ |
| `DirectSubspaceRidout.coeff_sum_range_eq_coefficientNorm` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L133) | PCQ |
| `DirectSubspaceRidout.coefficientNorm_one_le` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L148) | PCQ |
| `DirectSubspaceRidout.lead_abs_le_coefficientNorm` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L160) | PCQ |
| `DirectSubspaceRidout.root_lead_norm_le_coefficientNorm` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L169) | PCQ |
| `DirectSubspaceRidout.scaled_root_isIntegral_and_pow` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L240) | PCQ |
| `DirectSubspaceRidout.complex_det_norm_le` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L331) | PCQ |
| `DirectSubspaceRidout.splittingField_finrank_bounds` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L358) | PCQ |
| `DirectSubspaceRidout.aeval_real_to_complex` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L398) | PCQ |
| `DirectSubspaceRidout.exists_root_at_infinitePlace` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L407) | PCQ |
| `DirectSubspaceRidout.splittingField_discr_bound` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L439) | PCQ |
| `DirectSubspaceRidout.splittingField_log_discr_le` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L684) | PCQ |
| `DirectSubspaceRidout.finrank_ringOfIntegers_over_rat_integers` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L717) | PCQ |
| `DirectSubspaceRidout.ratPrimeSpectrum` | [definition](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L750) | PCQ |
| `DirectSubspaceRidout.ratPrimeSpectrum_absNorm` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L768) | PCQ |
| `DirectSubspaceRidout.ratPrimePlace` | [definition](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L775) | PCQ |
| `DirectSubspaceRidout.ratPrimePlace_mem_iff_dvd` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L778) | PCQ |
| `DirectSubspaceRidout.rat_infinite_prod_eq` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L792) | PCQ |
| `DirectSubspaceRidout.ratPrimePlace_apply_int` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L801) | PCQ |
| `DirectSubspaceRidout.specOfPrimeOver` | [definition](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L858) | PCQ |
| `DirectSubspaceRidout.placeOfPrimeOver` | [definition](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L874) | PCQ |
| `DirectSubspaceRidout.placeOfPrimeOver_injective` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L878) | PCQ |
| `DirectSubspaceRidout.placesOverPrime` | [definition](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L886) | PCQ |
| `DirectSubspaceRidout.placesOverS` | [definition](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L895) | PCQ |
| `DirectSubspaceRidout.placesOverPrime_disjoint` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L900) | PCQ |
| `DirectSubspaceRidout.prod_placesOverS_int` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L922) | PCQ |
| `DirectSubspaceRidout.sum_log_absNorm_placesOverS_le` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L969) | PCQ |
| `DirectSubspaceRidout.one_le_abs_mul_padic_prod` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1030) | PCQ |
| `DirectSubspaceRidout.fin2_iSup` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1091) | PCQ |
| `DirectSubspaceRidout.finitePlace_intCast_le_one` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1102) | PCQ |
| `DirectSubspaceRidout.finiteNorm_coprime_int` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1109) | PCQ |
| `DirectSubspaceRidout.infiniteNorm_int_pair` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1134) | PCQ |
| `DirectSubspaceRidout.affineHeight_int_pair` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1142) | PCQ |
| `DirectSubspaceRidout.affineHeight_smul` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1165) | PCQ |
| `DirectSubspaceRidout.formHeight_zero_one_coords` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1179) | PCQ |
| `DirectSubspaceRidout.formHeight_root_le` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1218) | PCQ |
| `DirectSubspaceRidout.formAt` | [definition](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1347) | PQ |
| `DirectSubspaceRidout.formAt_zero` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1352) | PQ |
| `DirectSubspaceRidout.formAt_one` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1355) | PQ |
| `DirectSubspaceRidout.formAt_root` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1358) | PQ |
| `DirectSubspaceRidout.listHeight_formAt_bounds` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1366) | PCQ |
| `DirectSubspaceRidout.linIndep_pair_root` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1411) | PCQ |
| `DirectSubspaceRidout.linIndep_std_pair` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1427) | PCQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux` | [private theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1434) | PCQ |
| `DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1553) | PCQ |
| `DirectSubspaceRidout.ridoutExplicit_gt_basic` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1569) | PCQ |
| `effectiveSubspace_implies_effectiveRidout` | [theorem](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1648) | PCQ |
| `DirectSubspaceRidout.coeff_sum_range_eq_coefficientNorm._proof_1_1` | theorem | PCQ |
| `DirectSubspaceRidout.formAt._proof_1` | theorem | PQ |
| `DirectSubspaceRidout.formAt._proof_2` | theorem | PQ |
| `DirectSubspaceRidout.formAt_one._proof_1` | theorem | PQ |
| `DirectSubspaceRidout.formAt_root._proof_1` | theorem | PQ |
| `DirectSubspaceRidout.formAt_root._proof_1_1` | theorem | PQ |
| `DirectSubspaceRidout.formAt_root._proof_1_2` | theorem | PQ |
| `DirectSubspaceRidout.formAt_zero._proof_1` | theorem | PQ |
| `DirectSubspaceRidout.formHeight_root_le._proof_1_1` | theorem | PCQ |
| `DirectSubspaceRidout.listHeight_formAt_bounds._proof_1_1` | theorem | PCQ |
| `DirectSubspaceRidout.listHeight_formAt_bounds._proof_1_3` | theorem | PCQ |
| `DirectSubspaceRidout.placeOfPrimeOver.eq_1` | theorem | PCQ |
| `DirectSubspaceRidout.placesOverPrime._proof_1` | theorem | PCQ |
| `DirectSubspaceRidout.placesOverPrime._proof_2` | theorem | PCQ |
| `DirectSubspaceRidout.placesOverPrime._proof_3` | theorem | PCQ |
| `DirectSubspaceRidout.placesOverS._proof_1` | theorem | PCQ |
| `DirectSubspaceRidout.ratPrimePlace.congr_simp` | theorem | PCQ |
| `DirectSubspaceRidout.ratPrimePlace.eq_1` | theorem | PCQ |
| `DirectSubspaceRidout.ratPrimeSpectrum._proof_1` | theorem | PCQ |
| `DirectSubspaceRidout.ratPrimeSpectrum._proof_2` | theorem | PCQ |
| `DirectSubspaceRidout.ratPrimeSpectrum.congr_simp` | theorem | PCQ |
| `DirectSubspaceRidout.rat_infinite_prod_eq._simp_1_1` | theorem | PCQ |
| `DirectSubspaceRidout.rat_infinite_prod_eq._simp_1_2` | theorem | PCQ |
| `DirectSubspaceRidout.ridoutExplicit_gt_basic._proof_1_1` | theorem | PQ |
| `DirectSubspaceRidout.ridoutExplicit_gt_basic._proof_1_2` | theorem | PQ |
| `DirectSubspaceRidout.ridoutExplicit_gt_basic._proof_1_3` | theorem | PQ |
| `DirectSubspaceRidout.ridoutExplicit_gt_basic._proof_1_4` | theorem | PQ |
| `DirectSubspaceRidout.ridoutExplicit_gt_basic._proof_1_5` | theorem | PQ |
| `DirectSubspaceRidout.ridoutExplicit_gt_basic._proof_1_6` | theorem | PQ |
| `DirectSubspaceRidout.ridoutExplicit_gt_basic._proof_1_7` | theorem | PQ |
| `DirectSubspaceRidout.root_lead_norm_le_coefficientNorm._proof_1_1` | theorem | PCQ |
| `DirectSubspaceRidout.root_lead_norm_le_coefficientNorm._proof_1_2` | theorem | PCQ |
| `DirectSubspaceRidout.scaled_root_isIntegral_and_pow._proof_1_1` | theorem | PCQ |
| `DirectSubspaceRidout.scaled_root_isIntegral_and_pow._proof_1_2` | theorem | PCQ |
| `DirectSubspaceRidout.scaled_root_isIntegral_and_pow._proof_1_3` | theorem | PCQ |
| `DirectSubspaceRidout.scaled_root_isIntegral_and_pow._proof_1_4` | theorem | PCQ |
| `DirectSubspaceRidout.scaled_root_isIntegral_and_pow._proof_1_5` | theorem | PCQ |
| `DirectSubspaceRidout.specOfPrimeOver._proof_1` | theorem | PCQ |
| `DirectSubspaceRidout.specOfPrimeOver._proof_2` | theorem | PCQ |
| `DirectSubspaceRidout.specOfPrimeOver.eq_1` | theorem | PCQ |
| `DirectSubspaceRidout.splittingField_discr_bound._proof_1_1` | theorem | PQ |
| `DirectSubspaceRidout.splittingField_discr_bound._proof_1_2` | theorem | PCQ |
| `DirectSubspaceRidout.splittingField_discr_bound._proof_1_3` | theorem | PCQ |
| `DirectSubspaceRidout.splittingField_discr_bound._proof_1_4` | theorem | PCQ |
| `DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit._proof_1_1` | theorem | PQ |
| `DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit._proof_1_2` | theorem | PQ |
| `DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit._proof_1_3` | theorem | PQ |
| `DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit._proof_1_4` | theorem | PQ |
| `EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight.congr_simp` | theorem | PCQ |
| `EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight.congr_simp` | theorem | PCQ |
| `EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight.congr_simp` | theorem | PCQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_1` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_11` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_12` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_13` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_14` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_15` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_16` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_2` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_3` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_4` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_5` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_6` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_7` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_8` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._proof_1_9` | private theorem | PQ |
| `_private.DirectArrow_Subspace_Ridout_Complete.0.DirectSubspaceRidout.subspace_threshold_lt_ridoutExplicit_aux._simp_1_10` | private theorem | ∅ |
| `effectiveSubspace_implies_effectiveRidout._proof_1_1` | theorem | PQ |
| `effectiveSubspace_implies_effectiveRidout._proof_1_12` | theorem | PCQ |
| `effectiveSubspace_implies_effectiveRidout._proof_1_2` | theorem | PCQ |
| `effectiveSubspace_implies_effectiveRidout._proof_1_3` | theorem | PCQ |
| `effectiveSubspace_implies_effectiveRidout._proof_1_4` | theorem | PCQ |
| `effectiveSubspace_implies_effectiveRidout._simp_1_10` | theorem | PCQ |
| `effectiveSubspace_implies_effectiveRidout._simp_1_11` | theorem | P |
| `effectiveSubspace_implies_effectiveRidout._simp_1_5` | theorem | P |
| `effectiveSubspace_implies_effectiveRidout._simp_1_6` | theorem | P |
| `effectiveSubspace_implies_effectiveRidout._simp_1_7` | theorem | P |
| `effectiveSubspace_implies_effectiveRidout._simp_1_8` | theorem | P |
| `effectiveSubspace_implies_effectiveRidout._simp_1_9` | theorem | P |

</details>

## Wiki validation

`python3 wiki/tools/submit_inbox.py` accepted exactly one entry, `20261210-042701_gate-b-audit-6_r7-subspace-ridout_a85c.md`, SHA-256 `a9814a52389f8a20af964288d3c397af243c2d482a72bec1d133a3715ee119bb`. Its contributor field uses the audit role and all source links are repository-relative.

`uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited **0** after submission. The nine attack checks, the arithmetic framework and the B13 SymPy certificate passed. The validator reported 19 pages, 41 Lean inventory rows, 50 valid ledger/archive pairs and zero broken internal links.
