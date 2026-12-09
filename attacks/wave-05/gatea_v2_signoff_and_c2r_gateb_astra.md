# Wave 5 Gate A v2 and W4L-c2r Gate B

**Decision at `3a4687321df7cf25e6805ed90a565acf0906bed2`. Hold all three stubs for their advertised mathematical scope. Accept the 16 W4L-c2r theorems as qualified standalone helpers.** All four unchanged files compiled on Lean 4.34.1, passed kernel replay, and passed the full imported-environment scan. The dispatch decisions turn on what the locked types let a prover submit. [Review protocol](../../tools/spec_integrity_checklist.md#L21-L40) · [Dispatch manifest](gate_a_stubs/GATE_A_CONTRACTS_v2.md#L132-L263)

| Slot | Verdict | Deciding result |
|---|---|---|
| W5-05 v2 | **PATCH-BEFORE-DISPATCH** | At every real irreducible cubic root, a bare irrationality measure is equivalent in Lean to existence of the full multi-orbit system. One fixed quadratic supplies all the auxiliary polynomials. |
| W5-07 v2 | **PATCH-BEFORE-DISPATCH** | The purported Artin product accepts three constant functions. At zero cancellation budget a detector accepts the right-hand Dirichlet series of a function with residue 1. A family with two Boolean labels proves the entire converse target. |
| W5-08 v2 | **PATCH-BEFORE-DISPATCH** for the K3/ADE sign-off | The same admissible lattice labels both a bounded complex ball with positive distance between distinct points and all of ℂ² with zero-distance coverage. The direct archive arrows, compact-minimum lemma, and conditional cone obstruction retain their stated meanings. |
| W4L-c2r | **QUALIFY** · `[lean-helper]` | The polynomial descent, degree floor, rational gap, six Halley identities, and two-integer ratio bound are correct. The exported cubic satisfier admits order zero, and the arithmetic interpretation needs further inputs. |

## Kernel and source custody

The four source copies used by the compiler matched the pinned Git blobs. The closure manifest and the prior v1 report also matched the pin. The shared checkout had advanced to `abe9107` at inspection. All locations below refer to the audited bytes at `3a46873`. The ten direct archive imports span the three stubs. W4L-c2r imports only Mathlib. [Manifest](gate_a_stubs/GATE_A_CONTRACTS_v2.md#L12-L24) · [Previous review](gateb_c3r_and_gatea_review_astra.md#L17-L30)

| Pinned file | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| [W5-05 v2](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean) | 1,156 | 58,666 | `10cb4e5d7dbe90dc12b966641524acd11ec8cd4a2054a0bf01dbe326a9330f3d` |
| [W5-07 v2](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean) | 1,208 | 58,853 | `ac82913873fc2a19991f98ab24f5ed283538e767bcacd5186a5088fc6181524b` |
| [W5-08 v2](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean) | 821 | 41,907 | `74732be8b25c9bac27fd9ab3cbe097b39c931479327c300094e53b4ee083f8b7` |
| [W4L-c2r](../lean_direct/Wave14_Front1_Diophantine_Formal.lean) | 724 | 27,899 | `105d539e440b9b31a15d03816987146fdcf8b01358bc066a2fa52ebf7743c6f1` |
| [v2 closure manifest](gate_a_stubs/GATE_A_CONTRACTS_v2.md) | 263 | 37,536 | `56d1e2e578e8c08deac9ea5625569ddbafc026ba6d8bda3e3fe87d604aafdfac` |
| [v1 red-team report](gateb_c3r_and_gatea_review_astra.md) | 1,341 | 86,406 | `84b28ad2d8595fc658b1a829e97be7cf4a15a62803750a8cb980b150e87269ef` |

The toolchain used Lean `5045d0056413266e57c625dcd7c365b10e377c52` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Times are seconds for source compilation and the toolkit public-theorem pass. Each replay line was `replaying <module>` for the indicated compiled object. *Toolkit compile and audit* *(private archive)*

| Module | Compile rc / errors / warnings | Seconds, compile / public audit | Named theorems, public / private | All stored / private kernel names | Replay rc | Compiled object SHA-256 |
|---|---|---|---|---|---:|---|
| W5-05 | 0 / 0 / 0 | 27.024 / 3.698 | 11 / 5 | 239 / 7 | 0 | `f44b203954fc9145ea57e7667aee36c161e87df02e38be5004d63b8b8600ed59` |
| W5-07 | 0 / 0 / 0 | 25.263 / 3.945 | 9 / 14 | 407 / 86 | 0 | `b90036844314aebf691c078f8153cea8e7adb6d22b82ed3913325dfcf08cdbb2` |
| W5-08 | 0 / 0 / 0 | 24.980 / 4.234 | 13 / 1 | 139 / 1 | 0 | `63be386799b569f0d70a01090ad8725c4412a41a7292790163a9680781a2a68c` |
| W4L-c2r | 0 / 0 / 40 | 24.981 / 4.231 | 16 / 0 | 56 / 0 | 0 | `cf4e6eb887b7c815e36abb8ec6c477a74cfca214626be2d98d4157efa7813b8a` |

The toolkit audited 49 public theorems. The separate driver used each imported module's `header.moduleData[i].constNames`, checked the actual constant by kernel name, and applied `Lean.collectAxioms` and `#print axioms` to each of the **841** stored declarations, including 94 private names. For each declaration it also followed referenced constants in types and bodies through the four candidate modules and all ten archive imports. The official dependencies precede the archive in the import graph. The three stubs contributed 785 declarations and W4L-c2r contributed 56. All 841 had **zero** `sorryAx`, **zero** custom axioms, and **zero** paths to an archived lowercase `.statement`. Each of the ten imported placeholder controls returned `sorryAx`. A deliberate driver-only wrapper around `EffectiveRoth.statement` triggered both the path and axiom controls. The 69 named source theorems include 20 private proofs. The stored totals include generated declarations. The 40 W4L-c2r diagnostics are linter messages, including unused alternative tactics and unnecessary tactic sequencing.

## Thirteen v1 modules checked against v2

The v1 appendix contains 13 modules and 71 named proofs. Two modules audit the earlier W4L-c3r helper alone. The final one mixes helper boundary tests and archive tests. Counting all 13 as closed Gate-A exploits would misstate what they tested. [Original probe inventory](gateb_c3r_and_gatea_review_astra.md#L222-L1321) · [Closure claims](gate_a_stubs/GATE_A_CONTRACTS_v2.md#L31-L51)

| v1 module | What survives the v2 check |
|---|---|
| 1. `ProbeB` | The B55, B60, and finite-group sign controls are W4L-c3r results. They were never vulnerabilities in a Wave 5 stub. The v2 public-theorem count supplies no test of those claims. [Original](gateb_c3r_and_gatea_review_astra.md#L229-L334) |
| 2. `ProbeQuotient` | The quotient action on every class is a W4L-c3r theorem. Its warning about the arithmetic bridge survives. The v2 analytic functions can all equal 1. [Original](gateb_c3r_and_gatea_review_astra.md#L338-L405) · [v2 conclusion](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L453-L470) |
| 3. `ProbeSingle` | Closed for **every** zero coordinate denominator, for arity zero, and for any rational dummy root. The single-orbit degree floor, the two actual roots, and the plastic Roth specialization rechecked in `Core05`. [Pullback](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L103-L114) · [Irrationality](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L206-L212) |
| 4. `CubicCheat` | The affine-difference factor and unit shift are genuinely excluded. Two points within ¼ of the root differ by at most ½. The complete system-from-measure construction survives using a different quadratic and nearby rational coordinates. [Datum](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L145-L182) |
| 5. `ProbeRothReuse` | Still works at its original logical strength. `ArchiveReuse.both` builds both v2 benchmark targets from an explicit `EffectiveRoth.Statement` hypothesis at exponent 9/4. The unconditional dispatch signature still demands a proof without that hypothesis. [Benchmarks](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L598-L616) |
| 6. `ProbeGap` | Closed for the injected target, fractional degree, negative discriminant slopes, zero lifted radical, and omitted B89. The real-envelope gap still follows by elementary inequalities. `V2Gap.cover_iff` leaves precisely B88 **and** B89. The general pointwise arithmetic saving is a further open obligation. [Envelope and transfer](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L487-L560) · [Four conjuncts](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L625-L640) |
| 7. `Probe07` | All composite mass, the identically empty character family, and a literal pole of the represented genuine quotient are excluded. A pole in the analytic continuation of its right-half-plane series still passes. The class-group core and sharp order arithmetic survive. [Weight](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L87-L109) · [Channels](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L114-L169) |
| 8. `ProbeConverse` | Both missing clauses are present, including failure beyond every cutoff and the value at 2. `ChecksConverse.converse` proves the entire strengthened target with two labels and one function per side of the cutoff, independent of the labels. [Locked type](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L425-L435) |
| 9. `ProbeModels` | A singleton at an admissible prime ≥5, an empty type at any admissible conductor, and an untwisted pole at 2 are excluded. Two copies of the same twist pass. Untwisted values on the left and the relationship to shifted twists remain free. The literal-pole and continuation tests have different outcomes. [Twist hypotheses](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L352-L390) |
| 10. `ProbePacket` | Repeated Q/R packets, the all-scalar cubic, and the zero/one flip are excluded. The shipped Frobenius assignment fails at 13. A normalized degree-12 flip exists for any certificate with the trivial character. [Packet](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L241-L287) · [Flip](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L336-L346) |
| 11. `Probe08` | The two-point model and arbitrary distance field are closed. Opposite answers for one lattice survive on genuine complex domains. Compactness now supports an actual minimum argument. The arithmetic height implication has been replaced by a sound conditional cone obstruction. The sphere and punctured-space clauses are already derivable, leaving the two Kummer counts. [Model](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L313-L335) · [Targets](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L387-L420) |
| 12. `ProbeLattice` | Closed for every symmetric rational intersection form with an extra positive direction, including the original diagonal matrix. The real signature follows from rationality. The matrix can still be odd for an alleged K3. [Hodge index](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L288-L311) |
| 13. `ProbeLimits` | The positive-denominator, energy, and nested-quotient subtests belong to W4L-c3r. Both geometry controls still hold. The full R9 would imply finite target point types, and reducible inputs refute both predicates in PlaneGenus. [Original](gateb_c3r_and_gatea_review_astra.md#L1273-L1320) · [Archive endpoints](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L364-L376) |

## W5-05 · Cubic systems and number-field covers

**A general countermodel.** The checked theorem `CForge.system_iff_measure` gives, for every `hc : IsIrreducibleCubicRoot f γ` and every baseline `μ₀`,

```lean
Nonempty (MultiOrbitCubicSystem f γ μ₀) ↔ Nonempty (EffectiveIrrationalityMeasure γ μ₀)
```

The forward implication uses the submitted soundness proof. The nonzero integral evaluation gives a lower bound of 1, the auxiliary tail costs less than ½, and the primary budget gives the desired strict inequality. The finite-denominator argument then makes the bound valid for all positive denominators. The reverse implication uses one polynomial for every root, every denominator, and both benchmarks. [Large-denominator soundness](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L251-L342) · [Small denominators](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L344-L458)

1. Set `P=(X₀−X₁)(X₀−X₂)+(X₀−X₃)(X₁−X₂)`. Its exact partial degrees are `(2,1,1,1)`. No `Xᵢ−Xⱼ−c` divides it for any distinct indices or any rational `c`. It vanishes on the entire diagonal. For every real center and all four coordinates, `|P(u)| ≤ 4 Σᵢ |uᵢ−γ|²`. Taking all contact orders equal to 2 gives degree-to-contact sum 5/2. Thus the polynomial passes the global contact estimate, including away from the selected tuple. [Tested fields](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L145-L164)
2. For a close primary value `x=p/q`, round `1/(γ−x)` to the nearest integer `k`. Then `k≠0`. Put `n=|k|` and `u=x+1/k`. All three auxiliaries may equal `u`. They differ from the primary. Rounding gives `n|u−γ|≤1/8` and `n|γ−x|≤9/8`. The primary polynomial specializes to `(X−u)²`. At the tuple its value is `1/n²`, so `denomScale=n²` clears it to the integer **1**. The scaled auxiliary tail is at most `12/64<1/2`. [Nearness, distinctness and integer witness](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L165-L182)
3. Given a bare large-denominator bound `c/q^μ < |γ−x|`, take the new constant `min (1/4) (c/4)`. The previous inequalities give `n c'/q^μ≤9/32`, so the exact primary budget `8(n c'/q^μ)²≤1` holds. The full scratch constructor uses a padded presentation of the auxiliary fraction. Even its **reduced** denominator suffices. Since `u−x=1/k`, the reduced denominator `n` divides `q·den(u)`. Hence `n²≤q²·den(u)³`. The scratch theorem `Precision.reduced_aux_scale` checks this for every input. The evaluated fraction is already 1/n² in lowest terms. Requiring reduced auxiliary coordinates or the least clearing scale would leave the counterfeit intact. [System budget](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L188-L204)

**Existence and effectivity.** The shipped Padé example is meaningful at the datum level. For the true root of `T³−2` it uses `P=2X₁³−3X₀X₁²+2`, coordinates `(5/4,63/50)`, integer 23,626 at scale 500,000, and contact orders 1 and 2. Its diagonal is `2−T³`. Both benchmark root predicates are inhabited. `ArchiveReuse.both` constructs both complete breakthrough targets under the explicit upper-case archive hypothesis at `n=3`, giving `μ=9/4`. Thus the universal types admit systems if the requisite bound is available. Mathematically even classical ineffective Roth yields existence of such constants for these algebraic irrationals, by absorbing finitely many exceptional denominators. Neither numerical effective constants nor generation by an independent Padé construction follow from the existential type. No unconditional new effective exponent or genuine uniform Padé family was established in this audit. [Positive fixture](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L873-L910) · [Integer and contact](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L1015-L1079) · [Archive threshold](../../statements_only/statements_only/EffectiveRoth.lean#L12-L25)

**Cover transfer.** The source `AllFieldsAt` inequality is applied at an actual number-field element `y`. Multiplication by the nonnegative extension degree and the two witness inequalities proves the desired height bound. The v1 direct projection has gone. The frozen `Nonempty CoverSavingEnvelopeDatum` exhibits scalar data with `A_src=4, B_src=1/7`. It supplies neither a field extension nor an instance for the symmetric source slopes in the actual target. The witness still permits any `y∈K∖{0,1}` meeting the two inequalities. There is no morphism taking `y` to `x`. Arbitrarily choosing an extension, or taking `B_out,C_out` huge but fixed, does not by itself give those inequalities for every base point. [Typed arithmetic witness](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L523-L560) · [Scalar fixture](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L1082-L1111) · [Archive height](../../statements_only/statements_only/AbcInequalityRelative.lean#L14-L18)

For the unchanged point `y=algebraMap F K x` over ℚ, assume the stated B88 floor and the symmetric positive source slope `A`. Write `r_F,r_K` for the normalized radicals and `d_K` for the lifted normalized discriminant. Since `d_F=0`, `r_F≤r_K+d_K`. The transfer inequality forces `(2A−A_tgt)r_F≤C_out` by degree ≥2 and nonnegative source error. The scalar implication is kernel-checked in `BoundaryTest.unchanged_point_cover_bound`. Taking rational integers `x=p` for increasing primes gives `r_F≥log p`. Thus that particular lift cannot work uniformly. A changing point of a genuine cover is outside this obstruction. There is no verified arithmetic witness for the full cover mechanism here, and no proof of its impossibility for general `y`. The per-index existential output also leaves open the particular explicit functions in the archive's `SlopeOneExplicit`. [B88 and B89](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L467-L481) · [Per-index transfer](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L631-L640) · [Explicit family](../../statements_only/statements_only/AbcInequalityRelative.lean#L46-L57)

**Dispatch patch.** The quick scoped edit to the manifest is to accept core A/C and the named bivariate obstruction E, and remove B₁/B₂ and D as evidence of a *method* until an arithmetic family is specified. A/C retains the B88 conservation and B89 fixed-slope obligations. For E, a nonzero diagonal pullback in two variables is justified by `ker(P↦P(T,T))=(X₀−X₁)`. Isotropic order forces the rational cubic to divide the diagonal with the stated multiplicity. The formal proof of E remains a return obligation. [Target signatures](gate_a_stubs/GATE_A_CONTRACTS_v2.md#L143-L187) · [Bivariate obstruction](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L642-L655)

For the cubic method, a one-field regression against the entire diagonal-ideal attack is `hdiag_poly : MvPolynomial.aeval (fun _ : Fin m => (Polynomial.X : Polynomial ℤ)) P ≠ 0`. The checked diagonal calculations reject the forgery and preserve the benchmark Padé datum. Some legitimate multivariate methods can use a zero diagonal, so the alternative is to certify their specific independent orbits. A method-level return should specify the integer recurrences/maps, reduced coordinate and clearing formulas, and a uniform coefficient/denominator bound *before* selecting `p,q`. Require identified positive rational constants or a verified effective formula if effectivity is claimed. For a cover-method return, fix the finite cover independently of the input point. For an affine presentation `A(Y)/B(Y)`, include `B(y) ≠ 0` and `A(y) = algebraMap F K x * B(y)`, with evaluation after coefficient base change. Relate the degree used in the height estimate to that map and account for its height error in the existing uniform error term. These signature edits and the proof that a research construction inhabits them are different amounts of work. [Cubic datum](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L145-L182) · [Cover witness](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L528-L542)

## W5-07 · Poles, Euler products and twists

**The detector checks its entire convergence half-plane.** All three `LSeriesHasSum` obligations are genuine, normalization at 0 and 1 is present, and prime support is enforced at every index. At the other end of the computation `hgenuine_holo` *assumes* complex differentiability at the test point. Continuity there forces every finite simple-residue limit of the represented quotient to equal zero, for **any** cancellation bound. Scratch proves this in `PoleTest.forced_zero`. Differentiability at a point is weaker than holomorphy on a neighbourhood. The contract supplies no analytic continuation joining the test neighbourhood to the half-plane. [Series and detector](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L114-L169)

For a checked counterexample take the normalized Dirichlet series of `H=(ζ+1)/2`. On `Re(s)>2` put `J=H, R=1`. Elsewhere set `J=1`. On a neighbourhood of 1 the stored quotient is identically 1. Its true continuation from the right has residue ½. With weight supported at 2, unit twist, sensitivity 1 and bound ½, the observable is exactly ½. The reference channel is the actual ζ, of residue and observable 1. Every field of `QuotientPoleDetectorSpec 2 1` is satisfied. Even if the splicing hole is repaired and the holomorphy assumption removed, the numerical comparison with a *reference* residue of 1 permits this smaller actual residue. `Precision.small_true_residue_passes_comparison` checks the genuine lower-bound inequality at its true residue. [Reference-versus-genuine comparison](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L150-L169) · [Shipped calibration](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L1036-L1050)

**Zero-budget test.** The stronger `ZeroPole.zero_bound_hidden_pole` uses `H(s)=ζ(s)−2^(−s)`. Its Dirichlet coefficients are 1 at every positive index except 2, where the coefficient is 0. The series is normalized at 1. With precisely the same prime-2 observable and ζ reference, take `cancelBound=0`. The stored genuine function equals H on `Re(s)>2` and equals 1 near the test point. All detector fields type-check. Subtracting the entire term leaves residue **1** in the actual continuation. At a common zero, if `J=R`, `R(s₀)=0` and R is nonzero on a punctured neighbourhood, Lean's pointwise quotient takes value 0 at the center and 1 nearby. The analytically continued quotient is identically 1. Scratch proves the discontinuity in `HodgeAndGerms.common_zero_rejected`. A repaired detector should use a separate meromorphic quotient or its regular extension and require equality with J/R where R is nonzero. [Pointwise division and regularity field](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L114-L157)

**Euler packet and bridge.** Local factors have the prescribed degrees and identities for the chosen labels. In the supplied inhabitant every prime except 3 is assigned 5B. Exact factorization of the benchmark polynomial modulo 13 gives `(T+2)(T+5)(T³+5T²+2T−1)`, with distinct irreducible factors and nonzero discriminant modulo 13. The actual cycle type is therefore (1,1,3), hence 3A. `ChecksConverse.fake_prime13` checks the shipped kernel object's label at 13. The placeholder-free theorem `ChecksConverse.archiveBridgeFree` proves the **entire** locked archive bridge. Its Artin clause takes `f₃=f_R=f_J=1` independently of the packets, representations and archive premise. The ERH clause extracts the source's zero restriction, the order clause follows by linear inequalities, and the last two conjuncts use the existing witnesses. The possible equality case in the claimed sharp `4k` bound is `(z,a,b,c,d)=(0,−k,k,k,0)`. Tightness and an identification with orders of actual functions are absent from that type. [Quintic](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L56-L65) · [Model assignment](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L731-L742) · [Locked conjuncts](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L444-L470)

There is also an obstruction to using the intended input. `IsArchiveArtinBackedPacket` requires the supplied representation to be irreducible for each of χ₃, R and J. The intended 12- and 15-dimensional representations are direct sums of the indicated 3-, 4- and 5-dimensional constituents. Indeed an irreducible complex representation of A₅ has dimension at most √60, since the squares of the irreducible dimensions sum to 60. Even with a larger common finite Galois group, the local product identity for three genuinely backed packets would give `χ_J=χ_R+χ₃` on Frobenius classes at all unramified primes. Chebotarev and semisimplicity would then make J reducible. This last argument is mathematical, independent of the Lean proof by constants. [Factorization and backing](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L263-L302) · [Archive irreducible-representation hypothesis and Euler products](../../statements_only/statements_only/ArtinHolomorphy.lean#L34-L51)

**Converse and reciprocity.** The relative H5 hypothesis gives an analytic nowhere-zero multiplier on the closed half-plane in the precise `DifferentiableOn` sense. Multiplication and division by that multiplier really give the two directions of preservation. For each cutoff Q, take `CharAt q=Bool`, conductor `47535057387*q³`, and identical twists for both labels. Set the untwisted function and every twist with `q≤Q` to 1. Above Q let the twist be 1 on `Re(s)>1` and `1/(s−3/4)` on the other side. Its pole at 3/4 violates the absolute condition. An admissible conductor above every Q exists, for example `1+3*41959*(Q+1)`. The folded symmetry, zero at `1/2+i/100`, nonzero value at 2, and failure of normalization at infinity all hold for the specified polynomial. The zero is off the central *point* and still on the critical *line*. This is a nontrivial analytic separation for abstract families. The construction needs no Dirichlet character, L-function twisting law or common continuation, and neither H5 predicate tests the untwisted function. [Twist families and H5](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L348-L399) · [Converse target](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L417-L435)

A literal replacement of the labels by primitive characters while retaining `hchar_nonempty` would overconstrain the benchmark. The admissible integer 2 has no primitive character of conductor 2. In the checked proof `BoundaryTest.conductor_two`, the unit group modulo 2 is trivial and the unique character has conductor 1. A lower bound of two labels at large primes is also compatible with a constant family of cardinality two. The shipped example itself assigns value 1 to every shifted and untwisted function. [Admissibility](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L350-L376) · [Shipped family](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L1165-L1177)

The principal-ideal part of W5-07A remains substantive. `ChecksConverse.class_core_iff` reduces it exactly to finding primes of the two specified norms having equal classes. Applying a character to that equality gives the next conjunct. For the trivial character, taking `(1−X)¹²` at q and `(1+X)¹²` at p passes all six flip checks for **any** certificate. Its last conclusion repeats the imposed non-root condition at p. This flip has no specified relation to the benchmark Q factors. In the genuine ideal proof write `(α)=A/B` in lowest terms. Integrality of `qα,p/α` gives `B∣(q), A∣(p)`. Comparing norms forces `N(A)=p,N(B)=q`. Both ideals are prime and have the same class. That general deduction is a mathematical argument here. The specific three F₁₂ numerical witnesses were checked in the v1 review. [Certificate](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L313-L346) · [Locked reciprocity](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L403-L415) · [Prior certificate checks](gateb_c3r_and_gatea_review_astra.md#L65-L71)

**Dispatch patch.** Keep the ideal-class target and identify the unrestricted H5 comparison as an abstract helper. For the Artin result, add `Represents D.chi3 f₃ ∧ Represents D.R_pkt f_R ∧ Represents D.J_pkt f_J` to the return. `Precision.Represents` below gives the exact `HasProd` type over finite places of ℚ and `Precision.actual_product` derives the product identity using that prime ideals of ℚ have prime norm. The latter fact is an explicit premise of the scratch lemma. Require irreducibility for the individual constituents and define R and J by their direct sums or product factors. Bind the benchmark packet to the quintic's splitting field at all unramified primes, and bind the flip polynomial to the specified twin packet. Additional anchors alone cannot establish this. [Archive product](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L51) · [Packet backing](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L289-L302)

For the detector, an exact local type edit is `hmer : MeromorphicOn (fun s => J_fn s / R_fn s) Set.univ` for channels intended to continue globally. Alternatively specify one connected open domain containing the test point and meeting the series half-plane in an open set. To *deduce* simple-pole exclusion remove `hgenuine_holo` from the premises and require, for every admissible possible nonzero residue of the genuine channel, `cancelBound < ‖res‖ * kernelSensitivity`. The existing lower bound and cancellation then contradict it. A measured lower bound uniform over a separately justified residue spectrum gives this premise. Higher-order poles require an order bound or a principal-part observable. For arithmetic twists, index the undisturbed prime-to-modulus family by `(q,χ)` with `χ : DirichletCharacter ℂ q` and `χ.IsPrimitive`, and require a right-half-plane series with coefficients twisted from the **same** base by `χ₋₃·χ`. Quantify over admissible pairs and prove their conductors are unbounded. The finite-cutoff counterexample should retain its abstract-model type unless such a counterexample among genuine twists is supplied. An arithmetic realization of the repaired signatures requires a separate proof. [Detector comparison](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L142-L169) · [Twist index](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L350-L376)


## W5-08 · Complex geometry and the archive arrows

**The disc metric is intrinsic to the chosen subset.** A disc into a discrete subset is constant by connectedness, and each model requires a nonconstant disc at every point. This genuinely excludes the old Boolean example and arbitrary changes of the metric on a fixed U. On a chain-connected component the lengths have the stated Poincaré normalization. The definition assigns 1 to distinct endpoints with no connecting chain. This convention preserves the zero-pair test. The global triangle inequality can fail. In two disconnected copies of the unit disc, the distance in one copy from 0 to 0.9 is log 19 by Schwarz–Pick, and both distances via a point in the other copy are 1. The triangle inequality would give log 19 ≤ 2. For a full-distance claim use `ℝ≥0∞` with infinity across components or restrict to a single chain component. [Disc chains and the no-chain branch](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L74-L126) · [Nonconstant disc requirement](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L321-L335)

**Two analytic models for every admissible lattice.** In `DiscTest.ballModel L`, U is the open unit ball in `Fin 2 → ℂ` with its sup norm. A short affine disc through each point meets every local model condition. For any chain from p to q, the Schwarz bound on each disc and the Poincaré length lower bound give `dist p q ≤ 2L`. Taking the infimum gives a strictly positive disc distance for distinct points. The empty-chain-set fallback is also positive. In `DiscTest.flatModel L`, U is all of ℂ², and an entire affine line through each point supplies a distinct partner at zero distance. Scratch proves both outcomes and proves that *any* lattice can replace the lattice of an existing model without changing U. Both domains are honest complex surfaces. Neither construction realizes the prescribed K3/ADE contraction. No locked target quantifies over such a realization. [Model fields](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L313-L335) · [Five dispatch signatures](gate_a_stubs/GATE_A_CONTRACTS_v2.md#L223-L263)

A single global holomorphic embedding into ℂᴺ would itself misdescribe the compact ADE-contraction setting. For a connected compact normal surface with only finitely many quotient singularities, each holomorphic function on its smooth locus extends across those points by Hartogs on the local finite quotient charts. The extension is constant by compactness. Coordinate functions of a proposed global embedding would all be constant. This mathematical obstruction concerns that specific intended realization. The shipped punctured ℂ² example is a valid affine example of the chain definitions. [Prior geometric setting](../wave-04/webui_audit_w4_07_carbon.md#L124-L135) · [Affine test model](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L624-L636)

**Hodge index is correctly tested over ℤ.** For a nonzero rational vector in H⊥, multiply by the product of its finitely many positive coordinate denominators. Orthogonality scales linearly and the square scales by the square of this positive integer. The theorem `HodgeAndGerms.rationalHodge` checks strict negativity over ℚ for every lattice accepted by the frozen type. Over ℝ choose a rational basis of the rational hyperplane H⊥. Positivity of the restricted form at a real vector would persist at nearby rational vectors. The restriction is therefore negative semidefinite. In a negative semidefinite symmetric form a vector of square zero is in the kernel. A singular rational matrix has a nonzero rational kernel vector by elimination. This rules out real null directions as well. Together with H²>0 this gives signature (1,ρ−1). The proof uses rational coefficients and finite dimension. The previous two-positive-direction countermodel is closed. [Integral form and orthogonal complement](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L269-L299)

The signature does not make a lattice a surface Picard lattice. `GeomCore.oddK3` constructs `diag(1,−2)`, `H=e₀`, one root `e₁`, and the K3 flag. Every field holds, including Hodge index, although H²=1. On a K3 surface Riemann–Roch gives `χ(O(D))=2+D²/2`, so divisor squares are even. The Enriques Boolean also has no associated quotient or rank-10 numerical-lattice condition. The E₈ record adds the negative-definite unimodular root Gram condition and perpendicular degree-one anticanonical class. The locked outputs ask for no weak del Pezzo surface or deletion map. [Two lattice structures](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L284-L358)

**Sphere exit and counting.** With failure of GeneralType, the uniform positive separation must fail. A continuous nonnegative function on the specified nonempty compact S attains its minimum. A strictly positive minimum would give the forbidden separation. The minimizer therefore has value zero, belongs to U, and differs from x. Both analytic hypotheses do real work in this version. Without compactness use `U=ℝ, Sₓ=(x,x+1], d(x,y)=|x−y|`. Without continuity take `Sₓ=[x+1,x+2]`, let `d(x,x)=0, d(x,x+1)=1` and give other y distance `|y−(x+1)|`. In each case every S has infimum zero and every distinct distance is positive. Conversely any known zero partner gives a compact singleton S satisfying the exit implication even with GeneralType false. The source of the exit condition on an actual surface remains a geometric obligation. [Uniform separation](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L378-L400)

`GeomCore.only_counts` proves in Lean that the entire D target is equivalent to its two literal cardinal equalities, using the compact-minimum argument and the two already-proved punctured-space conjuncts. Independent enumeration in this audit tested every one of the 65,535 nonempty deletions. An empty kept set contributes 1. Translating a nonempty ternary-closed kept set by a kept point gives a subset containing zero and closed under addition, so the original kept set is an affine subspace. Kept sizes 1, 2, 4 and 8 contribute 16, 120, 140 and 30 respectively. This gives **307 good and 65,228 bad**. An empty deletion is excluded, and full deletion is good. The reported equalities were checked by enumeration and this finite-space argument. A Lean proof of the two cardinal equalities, and the geometric identification of this predicate with an orbifold classification, are separate claims. [Combinatorial predicate](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L273-L282) · [Geometric classification in prior work](../wave-04/webui_audit_w4_07_carbon.md#L125-L132)

**The archive bridge is faithful.** An affine chain uses literal endpoints. The archive `Chain.refl` and `Chain.step` also allow arbitrary nonzero projective scalars. For an entire g, rescale the disc to `z↦g(Rz)` and set `a=w/R` to make the Poincaré length tend to zero. Using scalar 1 in both archive constructors gives arbitrarily short archive chains. The archive permits either proportional endpoints or two endpoints in Δ. A nonradial endpoint and at least one endpoint outside Δ contradict it. The optional cone target instantiates S and Δ with the actual `Brody.cone` and the zero set of `Brody.value`. Scratch proved the exact target. For `M=1, s=0, r=1, B₀=1, θ=0`, the cone is exactly punctured ℂ². With `h=1` and `g(z)=(1,z)`, the exceptional set is empty and `w=1` gives a nonradial endpoint. In contrast the exponential radial curve used for affine zero-distance coverage alone would satisfy the archive's proportionality alternative. The new locked target addresses an obstruction to a premise of the logarithmic-height theorem. The height inequality has its own arithmetic inputs. [Archive constructors and disjunction](../../statements_only/statements_only/BombieriLangHeights.lean#L236-L243) · [Cone and height clause](../../statements_only/statements_only/BombieriLangHeights.lean#L365-L370) · [Bridge](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L219-L265) · [Two different entire curves](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L708-L752)

**Exact archive arrows.** Scratch proves the plane-height component of R8 by presenting a two-coordinate point as its two coordinates and taking the max bound. Thus R8 is equivalent to `MordellPlaneCurves.Statement → PlaneGenus`. The separately demanded unconditional PlaneGenus still compares the archive's valuation/Riemann–Roch model with its geometric differential-genus model. Reducible polynomials, including zero, falsify both sides. For R9, the source's `Count` conjunct concerns coordinate sets with a general-type hypothesis. Assigning that projection directly to `UniformMordellCount.Statement` failed the guarded type check. The requested target bounds the extended-natural cardinal of the curve's scheme points and entails their finiteness for genus at least two. These are genuine proof obligations. This review does not assert the full arrows. [R8 and unconditional PlaneGenus](../../statements_only/statements_only/EffectiveMordell.lean#L96-L107) · [R9 source](../../statements_only/statements_only/UniformBombieriLang.lean#L86-L100) · [R9 target](../../statements_only/statements_only/UniformMordellCount.lean#L54-L71)

**Dispatch patch.** The five existing signatures may be sent immediately under the explicit scope *archive arrows, affine disc lemmas, and finite combinatorics*. Change the manifest's realization claim and name the current record as an affine disc domain with independent lattice data. This is sufficient for that narrower dispatch. To retain the K3/ADE claim, quantify the geometric theorem over a specified surface/contraction, take U as its actual smooth locus and the intersection form from its divisor classes, and define disc chains in holomorphic charts of that same locus. `∀ v, Even (latticePairing nsMatrix v v)` removes the odd K3 witness. Realization still requires the surface and its intersection form. An immediate alternative signature is the honest obstruction `∃ L, (∃ M : NonAffineK3ADEComplexModel 2, M.lattice = L ∧ IntrinsicSmoothLocusZeroDist M.U) ∧ (∃ M : NonAffineK3ADEComplexModel 2, M.lattice = L ∧ ¬ IntrinsicSmoothLocusZeroDist M.U)`. The two scratch constructors prove it. A universal K3 result from the current record would be false. [Scope named in the stub](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L12-L42) · [Literal dispatch contract](gate_a_stubs/GATE_A_CONTRACTS_v2.md#L225-L253)

## W4L-c2r · Audit of all 16 source theorems

**QUALIFY · `[lean-helper]`.** Multiplicity descent, the cubic degree floor, the rational gap, all six Halley identities and the balanced-ratio bounds hold on their stated domains. The worked positive and negative fixtures exercise each group of results. The strength of the exported existential witnesses, and the distinction between a polynomial degree and an arithmetic denominator estimate, matter when reusing these results. The original dispatch expressly permits a coefficient perturbation for unconditional identities. [Requested mathematics and controls](../wave-04L/web_ui_prompts/prompt_w4L_c2r_56pro_front1_diophantine_formal_lean.md) · [Source audit block](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L701-L724)

| # | Source theorem | Verification and qualification |
|---:|---|---|
| 1 | [irreducible_cubic_pow_dvd](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L31-L39) | **Pass.** The monic associate shows integrality over ℚ. The minimal polynomial divides every annihilator and is associated to f. A repeated root would make f divide its lower-degree nonzero derivative. Writing the real image as `(X−α)S` gives `S(α)≠0`. Induction then removes one copy of f for each order of vanishing. The divisibility itself holds also for N=0 and in characteristic zero for irreducibles of any positive degree. |
| 2 | [irreducible_cubic_degree_floor](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L245-L259) | **Pass.** Apply degree monotonicity for nonzero N to `f^h ∣ N` and use the exact degree 3 of f. At N=0 both divisibilities hold for h=2 while `natDegree 0=0`. The coefficient 3 comes from the degree of f. |
| 3 | [cubic_floor_exists_nontrivial_satisfier](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L265-L311) | **Qualify the type.** The body uses the requested `f=X³−2, N=f², h=2, α=2^(1/3)`, giving equality 6. In lowest terms a rational root would force 2 to divide numerator and denominator. A nontrivial factorization of a cubic has a linear factor and hence a rational root. The proof establishes irreducibility elementarily. The exported existential allows `h=0,N=1` at any such root, as `HelperTest.weak_existential` proves. Require h=2 and the displayed polynomials, or export the concrete facts, for a reusable sharpness certificate. [Irreducibility and equality](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L312-L377) |
| 4 | [cubic_floor_exists_counterexample_without_irreducible](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L384-L411) | **Pass.** For `f=(X−1)(X²+1), N=X−1, α=1, h=1`, the real root and vanishing conditions hold, while divisibility and `3≤1` both fail. |
| 5 | [rational_gap_lower_bound](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L420-L433) | **Pass, hypotheses can be weakened.** The nonzero integer determinant `p₁q₂−p₂q₁` has absolute value ≥1, giving the first bound with no coprimality or approximation assumption. The second uses the triangle inequality and `q₂^(−κ)≤q₁^(−κ)`. Scratch proves the conjunction for κ≥0, deriving `q₂>0` from q₁ and the order and deriving C≥0 from approximation. Distinctness in fact forces C>0. At `κ=−1, γ=0, (p₁,q₁)=(0,1), (p₂,q₂)=(1,3), C=1/9`, both approximation bounds hold and the scaled lower bound fails. |
| 6 | [rational_gap_exists_nontrivial_satisfier](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L528-L538) | **Pass.** The required one-denominator example takes γ=½ and the distinct rationals 0 and 1, with C=1, κ=3. It tests distinctness and joint satisfiability. Independently, `1/2,1/3` about γ=2/5 with C=2, κ=3 attain the determinant bound at distinct denominators. |
| 7 | [rational_gap_exists_counterexample_without_distinct](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L540-L553) | **Pass.** Using 0/1 and 0/2 with γ=0, C=1/10 and κ=5 gives zero approximation errors but the claimed scaled right side is 2/5. Equality of rationals can occur for different input pairs. |
| 8 | [halley_pure_identities](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L576-L586) | **Pass.** Over ℤ[X], `XQ−P=Xf`, `P′Q−PQ′=2f²`, and `P³−2Q³=(X³+2)f³` for the declared pure cubic, numerator and denominator. |
| 9 | [halley_pure_exists_nontrivial_satisfier](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L588-L608) | **Pass.** Coefficients of degrees 3, 4 and 3 establish that f, P and Q are nonzero. The theorem includes all three polynomial identities. Rational-map evaluation at a particular input would additionally require the denominator to be nonzero there. |
| 10 | [halley_pure_exists_counterexample_without_key_coefficients](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L610-L621) | **Pass for the stated mutation.** Adding 1 to P changes the constant coefficient of the first identity. This refutes the conjunction with those changed data. |
| 11 | [halley_plastic_identities](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L623-L634) | **Pass.** The three exact results are `XQ−P=Hf`, `P′Q−PQ′=138f²`, and `P³−PQ²−Q³=23(27X³+18X²+27X+25)f³` for the specified quartic pair and quadratic H. |
| 12 | [halley_plastic_exists_nontrivial_satisfier](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L636-L662) | **Pass.** Evaluation at 0 or 1 certifies that f, P, Q and H are nonzero polynomials. The three identities hold simultaneously for those data. |
| 13 | [halley_plastic_exists_counterexample_without_key_coefficients](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L665-L674) | **Pass for the stated mutation.** Replacing P by P+1 refutes `XQ−P=Hf` at coefficient zero. As in the pure case, the return does not independently mutate each derivative or composition coefficient. |
| 14 | [balanced_factor_ratio_ge_24_7](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L676-L684) | **Pass for the arithmetic, qualify the interpretation.** With `N=24c+7b, D=7c+2b`, the exact differences are `7N−24D=b` and `N−3D=3c+b`. Thus N/D≥24/7 for D>0. Under the dispatch interpretation N is degree and D is contact. The source docstring calls the quotient “contact/degree.” No factor-family construction appears in this theorem. |
| 15 | [balanced_ratio_exists_nontrivial_satisfier](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L686-L692) | **Pass.** `c=1,b=0` gives D=7, N=24 and exact equality. Scratch shows equality for the cross products exactly when b=0, including zero total. |
| 16 | [balanced_ratio_counterexample_without_pos](../lean_direct/Wave14_Front1_Diophantine_Formal.lean#L694-L699) | **Pass.** At c=b=0 the strict comparison fails. Scratch proves strictness is equivalent to `0<c ∨ 0<b` for naturals. |

The phrase “Baker/Thue denominator bound” here denotes one input to a Diophantine argument. The submitted theorem proves polynomial divisibility and a degree/contact floor assuming contact. For a denominator gap the separate real inequality gives `q₂≥q₁^(κ−1)/(2C)`. The proposed intermediate window `q₂=q₁^r` is excluded once `q₁^(κ−1−r)>2C`. Obtaining the two approximants and the constants is an additional requirement. Specializing the Halley identities to a rational map also requires the denominator and any relevant reduction checks. These results support a standalone helper promotion. [Intended application](../wave-04L/web_ui_prompts/prompt_w4L_c2r_56pro_front1_diophantine_formal_lean.md) · [Prior Front 1 interpretation](../../wiki/pages/10-verified-building-blocks.md#L563-L569) · [Tag rule](../../tools/spec_integrity_checklist.md#L35-L40)

## Reproduction and transcripts

The post-audit SHA-256 check matched **all four sources and the v2 manifest** against the advertised digests, the pinned Git blobs and the source table above. The v1 report also matched its pinned digest. There were 8,908 matching official package objects under the toolkit dependency path, including 8,530 Mathlib objects. Each of the ten archive sources matched its Git blob and the toolkit cache stamp. Compiling those exact sources in fresh scratch output reproduced each imported archive `.olean` byte for byte. No shared archive object was rebuilt in place. An initial replay lookup failed to find the candidate modules. The successful replay used canonical physical library paths and module names. *Toolkit cache and object layout* *(private archive)*

| Imported archive | Pinned source SHA-256 | Rebuilt and imported object SHA-256 |
|---|---|---|
| [AbcInequalityRelative](../../statements_only/statements_only/AbcInequalityRelative.lean) | `1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185` | `a43915a6ab1c8890aadb337b97d993259792be71f6b7b5b61462ef204259f10d` |
| [EffectiveMordellSharp](../../statements_only/statements_only/EffectiveMordellSharp.lean) | `4f9466274fd650396006e1d18a877d755c09e73ea7d721bc511311e0a1590566` | `cbc9e4d195a672772b7ba26429737f9151fd1e2b07e6b8054145de4eb220203a` |
| [EffectiveRoth](../../statements_only/statements_only/EffectiveRoth.lean) | `c7f5da17aac794d893f722db38bf2534de79d57581eecdd2e53d6f3cf576f548` | `fe17c0b98dbbcdc65be1e3c873780448bd8fd349f2f6ad9fd21a81f67f1adb48` |
| [ArtinHolomorphy](../../statements_only/statements_only/ArtinHolomorphy.lean) | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` | `ccfe5073403cac155df53a91c29b936e92efb90655536eb012812bd384ccb1cf` |
| [ExtendedRiemannHypothesis](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean) | `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f` | `d1d782acf246344d858137d9e624014438dcd53d45e51630183850081692f5ea` |
| [MordellPlaneCurves](../../statements_only/statements_only/MordellPlaneCurves.lean) | `c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47` | `5980036346ca781c50774f24f5eb816b113aad3b4460b671cbce102014e90c1a` |
| [EffectiveMordell](../../statements_only/statements_only/EffectiveMordell.lean) | `ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a` | `3fd567810eb1710abc31ec9734dff6057939ab7f708830de21a40ab4c26c4d22` |
| [UniformBombieriLang](../../statements_only/statements_only/UniformBombieriLang.lean) | `67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4` | `50fe0c3fdef205d1925d0fbb223b64adf87d12d274beba6534efc3a6b73638ba` |
| [UniformMordellCount](../../statements_only/statements_only/UniformMordellCount.lean) | `9bc7b753e1190f9dcc3cfccf39de4b6b8d20393c76bd3db34edeb5b2646d1166` | `48bace15017da0382b30bbc130960ca307c1f44c89135f6d4d882aff9d54b338` |
| [BombieriLangHeights](../../statements_only/statements_only/BombieriLangHeights.lean) | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` | `4c9ca16123cb907b67f0fd17e5afffc75226be051ba7c29ce1122240222951d0` |

The unchanged-file runs used `python3 tools/lean_4341_toolkit.py compile "$src" --out-dir "$audit_dir/$slot"`, with the slot directories `05`, `07`, `08`, and `B` under a temporary directory. For replay, put the pinned toolchain's `bin` on PATH and the four physical output `lib` paths, followed by the verified archive `lib` and official `pinned-deps`, on `LEAN_PATH`. Run `leanchecker -v "$module"` with the filename stem. The explicit replay of all four objects returned 0. Save `AuditFrozen.lean` below in the scratch directory and run `lean -j2 AuditFrozen.lean` against those exact imports to regenerate the declaration and positive-control transcripts.

<details>
<summary>Frozen compile and replay results</summary>

```text
GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2
Ensuring precompiled unmodified statements_only .oleans: ['AbcInequalityRelative', 'EffectiveMordellSharp', 'EffectiveRoth']
COMPILED CLEANLY (exit 0, 0 warnings, 27.02s). Auditing axioms...
AXIOM AUDIT: 11 theorems, exit=0, nonstandard=0, tag=[lean-direct] (3.70s)
replaying GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2
leanchecker exit 0

GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2
Ensuring precompiled unmodified statements_only .oleans: ['ArtinHolomorphy', 'ExtendedRiemannHypothesis']
COMPILED CLEANLY (exit 0, 0 warnings, 25.26s). Auditing axioms...
AXIOM AUDIT: 9 theorems, exit=0, nonstandard=0, tag=[lean-direct] (3.94s)
replaying GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2
leanchecker exit 0

GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2
Ensuring precompiled unmodified statements_only .oleans: ['MordellPlaneCurves', 'EffectiveMordell', 'UniformBombieriLang', 'UniformMordellCount', 'BombieriLangHeights']
COMPILED CLEANLY (exit 0, 0 warnings, 24.98s). Auditing axioms...
AXIOM AUDIT: 13 theorems, exit=0, nonstandard=0, tag=[lean-direct] (4.23s)
replaying GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2
leanchecker exit 0

Wave14_Front1_Diophantine_Formal
COMPILED CLEANLY (exit 0, 40 warnings, 24.98s). Auditing axioms...
AXIOM AUDIT: 16 theorems, exit=0, nonstandard=0, tag=[lean-helper] (4.23s)
replaying Wave14_Front1_Diophantine_Formal
leanchecker exit 0

```

</details>

<details>
<summary>W4L-c2r compiler diagnostics · 40 warning headers</summary>

```text
Wave14_Front1_Diophantine_Formal.lean:102:4: warning: Try `simp at hc` instead of `simpa using hc`
Wave14_Front1_Diophantine_Formal.lean:65:8: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:66:8: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:67:8: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:68:8: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:75:8: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:76:8: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:77:8: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:78:8: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:82:8: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:83:8: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:89:10: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:65:8: warning: Unused tactic linter: `exact minpoly.dvd ℚ α hαint hroot` does nothing
Wave14_Front1_Diophantine_Formal.lean:66:8: warning: Unused tactic linter: `exact minpoly.dvd (R := ℚ) hαint hroot` does nothing
Wave14_Front1_Diophantine_Formal.lean:67:8: warning: Unused tactic linter: `exact (minpoly.dvd hαint).2 hroot` does nothing
Wave14_Front1_Diophantine_Formal.lean:68:8: warning: Unused tactic linter: `exact (minpoly.dvd hαint).mpr hroot` does nothing
Wave14_Front1_Diophantine_Formal.lean:75:8: warning: Unused tactic linter: `exact minpoly.dvd ℚ α hαint hP` does nothing
Wave14_Front1_Diophantine_Formal.lean:76:8: warning: Unused tactic linter: `exact minpoly.dvd (R := ℚ) hαint hP` does nothing
Wave14_Front1_Diophantine_Formal.lean:77:8: warning: Unused tactic linter: `exact (minpoly.dvd hαint).2 hP` does nothing
Wave14_Front1_Diophantine_Formal.lean:78:8: warning: Unused tactic linter: `exact (minpoly.dvd hαint).mpr hP` does nothing
Wave14_Front1_Diophantine_Formal.lean:82:8: warning: Unused tactic linter: `exact minpoly.irreducible (R := ℚ) hαint` does nothing
Wave14_Front1_Diophantine_Formal.lean:83:8: warning: Unused tactic linter: `exact minpoly.irreducible ℚ α hαint` does nothing
Wave14_Front1_Diophantine_Formal.lean:89:10: warning: Unused tactic linter: `exact (hm_irred.1 hmUnit).elim` does nothing
Wave14_Front1_Diophantine_Formal.lean:366:22: warning: This simp argument is unused:
Wave14_Front1_Diophantine_Formal.lean:460:8: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:514:56: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:518:10: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:460:8: warning: Unused tactic linter: `ring` does nothing
Wave14_Front1_Diophantine_Formal.lean:514:56: warning: Unused tactic linter: `ring` does nothing
Wave14_Front1_Diophantine_Formal.lean:518:10: warning: Unused tactic linter: `rw [Real.rpow_add]` does nothing
Wave14_Front1_Diophantine_Formal.lean:538:15: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:538:15: warning: Unused tactic linter: `positivity` does nothing
Wave14_Front1_Diophantine_Formal.lean:553:15: warning: this tactic is never executed
Wave14_Front1_Diophantine_Formal.lean:553:15: warning: Unused tactic linter: `positivity` does nothing
Wave14_Front1_Diophantine_Formal.lean:583:22: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
Wave14_Front1_Diophantine_Formal.lean:585:22: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
Wave14_Front1_Diophantine_Formal.lean:586:22: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
Wave14_Front1_Diophantine_Formal.lean:631:26: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
Wave14_Front1_Diophantine_Formal.lean:633:22: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
Wave14_Front1_Diophantine_Formal.lean:634:22: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
```

</details>

All 69 named source theorems, public and private, reported the same three axioms. The complete stored census below also includes definitions, projections, generated theorems and private support constants. Each kernel-name line retains the exact result of `#print axioms`; only line wrapping is normalized. Sorting by kernel name makes runs comparable.

<details>
<summary>Frozen imported-environment driver · AuditFrozen.lean</summary>

```lean
import GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2
import GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2
import GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2
import Wave14_Front1_Diophantine_Formal

open Lean Elab Command
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def candidates : Array Name := #[`GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2, `GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2, `GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2, `Wave14_Front1_Diophantine_Formal]
def archives : Array Name := #[`AbcInequalityRelative, `EffectiveMordellSharp, `EffectiveRoth, `ArtinHolomorphy, `ExtendedRiemannHypothesis, `MordellPlaneCurves, `EffectiveMordell, `UniformBombieriLang, `UniformMordellCount, `BombieriLangHeights]
theorem indirectAuditControl : EffectiveRoth.Statement := EffectiveRoth.statement

def endpointHits (env : Environment) (start : Name) (localModules forbidden : NameSet) :
    NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut hits : NameSet := {}
  let mut pending := #[start]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden.contains n then hits := hits.insert n
    if n != start then
      let some i := env.getModuleIdxFor? n | continue
      if !localModules.contains env.header.moduleNames[i.toNat]! then continue
    let some c := env.checked.get.find? n | panic! "missing checked constant"
    for dep in c.getUsedConstantsAsSet do
      pending := pending.push dep
  return hits

run_cmd do
  let env ← getEnv
  let localModules := NameSet.ofList (candidates ++ archives).toList
  let endpoints := NameSet.ofList (archives.toList.map (· ++ `statement))
  for m in candidates do
    let some i := env.getModuleIdx? m | throwError "missing module {m}"
    for n in env.header.moduleData[i.toNat]!.constNames do
      let some c := env.checked.get.find? n | throwError "missing constant {n}"
      let hits := endpointHits env n localModules endpoints
      unless hits.isEmpty do throwError "{n} reaches endpoints {hits.toList}"
      let axs ← Lean.collectAxioms n
      let bad := axs.filter (fun ax => !(#[`propext, `Classical.choice, `Quot.sound] : Array Name).contains ax)
      unless bad.isEmpty do throwError "{n} has forbidden axioms {bad}"
      let k := if c.isTheorem then "THM" else "OTHER"
      logInfo m!"DECL|{m}|{n}|{privateToUserName n}|{k}"
      elabCommand (← `(#print axioms $(mkCIdent n)))
  for m in archives do
    let n := m ++ `statement
    let axs ← Lean.collectAxioms n
    unless axs.contains `sorryAx do throwError "positive control missed {n}"
    logInfo m!"CONTROL|{n}"
    elabCommand (← `(#print axioms $(mkCIdent n)))
  let hits := endpointHits env `indirectAuditControl localModules endpoints
  unless hits.toList == [`EffectiveRoth.statement] do throwError "ineffective traversal {hits.toList}"
  logInfo m!"PATHCONTROL|{hits.toList}"
#print axioms indirectAuditControl
```

</details>

<details>
<summary>GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2 · all 239 stored-declaration axiom results</summary>

```text
'GateA_W5_05_v2.CoverSavingEnvelopeDatum' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.A_src' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.A_tgt' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.B_src' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.B_tgt' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.discF' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.discK' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.err' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hA_strict_saving' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hA_tgt_gt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hB_src_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hB_tgt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hBase' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hLift' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hconservation_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hdiscF_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hdiscK_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.herr_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hhBase_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hhLift_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hheight_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hm_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hnet_slope_saving' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hradF_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hradK_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.hsource_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.m' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.radF' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.radK' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.CoverSavingEnvelopeDatum.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.c' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.hc_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.hmeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.hμ_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.hμ_lt_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.EffectiveIrrationalityMeasure.μ' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.ExactFixedToSlopeOneGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.IsDivisibleByLinearDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.IsIrreducibleCubicRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.IsSingleRationalOrbitPullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.C_arch' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.P' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum._proof_1' depends on axioms: [propext, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.coeffL1Budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.denomScale' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hC_arch_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hP_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.harch_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.haux_tail_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hcoeff_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hcoords_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hcubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hdeg_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hdeg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hdenom_le_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hdenom_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hdiag_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hdistinct_from_primary' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.heval_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hh_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hinteg_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hm_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hnot_linear_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hprimary_nonconst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hr_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.hratio_sum_lt_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.pVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.qVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.r' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicDatum.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem._proof_1' depends on axioms: [propext, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.c' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.datumAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.hc_le_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.hc_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.hcubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.hq₀_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.hμ_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.hμ_lt_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.q₀' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.MultiOrbitCubicSystem.μ' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.B_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.C_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.E_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.coverWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.hA₀_gt_target' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.NumberFieldCoverSavingMechanism.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.RadicalDiscriminantConservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.Target_W5_05_CoverConservationAndSlopeGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.Target_W5_05_CoverSlopeOneTransfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.Target_W5_05_IsotropicBivariateObstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.Target_W5_05_IsotropicBivariateObstruction._proof_1' depends on axioms: [propext]
'GateA_W5_05_v2.Target_W5_05_PlasticCubicBreakthrough' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.Target_W5_05_PureCubicBreakthrough' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.Target_W5_05_SingleOrbitAndArchiveRoth' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.ZeroCoverSiegelFixedSlopeAbc' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.bugeaudGyoryPlasticBaselineExp' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.bugeaudGyoryPlasticBaselineExp._proof_1' depends on axioms: [propext]
'GateA_W5_05_v2.bugeaudGyoryPlasticC' depends on axioms: [propext]
'GateA_W5_05_v2.clearedRationalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.coverSavingMechanism_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.cubic_root_ne_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.cubic_root_ne_rat._proof_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.cubic_root_ne_rat._proof_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.cubic_root_ne_rat._proof_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.cubic_root_ne_rat._proof_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound._proof_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound._proof_1_10' depends on axioms: [propext, Quot.sound]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound._proof_1_11' depends on axioms: [propext, Quot.sound]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound._proof_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound._simp_1_3' depends on axioms: [propext]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound._simp_1_4' depends on axioms: [propext]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound._simp_1_5' depends on axioms: [propext]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound._simp_1_6' depends on axioms: [propext]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound._simp_1_7' depends on axioms: [propext]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound._simp_1_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound._simp_1_9' depends on axioms: [propext]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound_ge_q0' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound_ge_q0._proof_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.normLogDiscr' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.plasticCubicPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.primaryUnivariateSpecialization' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.primaryUnivariateSpecialization.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.pureCubicPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.pureCubicPoly._proof_1' depends on axioms: [propext]
'GateA_W5_05_v2.pureCubicPoly.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_cover_exploits' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_cover_exploits._proof_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one._proof_1_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one._simp_1_10' depends on axioms: [propext]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one._simp_1_11' depends on axioms: [propext]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one._simp_1_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one._simp_1_13' depends on axioms: [propext]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one._simp_1_7' depends on axioms: [propext]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one._simp_1_8' depends on axioms: [propext]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one._simp_1_9' depends on axioms: [propext]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one.match_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one.match_1_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one.match_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one.match_1_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_zero_denom_rational_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.stub_falsifier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.stub_satisfier_check._proof_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.stub_satisfier_check._proof_1_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.stub_satisfier_check._proof_1_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.stub_satisfier_check._proof_1_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.stub_satisfier_check._simp_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.stub_satisfier_check._simp_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.thuePurePadePoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.thuePurePadePoly.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.voutierPureBaselineExp' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.voutierPureBaselineExp._proof_1' depends on axioms: [propext]
'GateA_W5_05_v2.voutierPureBaselineExp._proof_2' depends on axioms: [propext]
'_private.GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.0.GateA_W5_05_v2.thuePurePadePoly_coeff_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.0.GateA_W5_05_v2.thuePurePadePoly_eq_monomials' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.0.GateA_W5_05_v2.thuePurePadePoly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.0.GateA_W5_05_v2.thuePurePadePoly_not_linear_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.0.GateA_W5_05_v2.thuePurePadePoly_support_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.0.GateA_W5_05_v2.thuePurePadePoly_support_sub._simp_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.0.GateA_W5_05_v2.thuePurePadePoly_support_sub._simp_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

<details>
<summary>GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2 · all 407 stored-declaration axiom results</summary>

```text
'GateA_W5_07_v2.A5FrobClass' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass._sizeOf_1' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass._sizeOf_inst' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c1A' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c1A.elim' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c1A.sizeOf_spec' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c2A' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c2A.elim' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c2A.sizeOf_spec' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c3A' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c3A.elim' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c3A.sizeOf_spec' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c5A' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c5A.elim' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c5A.sizeOf_spec' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c5B' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c5B.elim' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.c5B.sizeOf_spec' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.casesOn' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.ctorElim' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.ctorElimType' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.ctorIdx' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.noConfusion' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.noConfusionType' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.ofNat' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.ofNat_ctorIdx' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.rec' does not depend on any axioms
'GateA_W5_07_v2.A5FrobClass.recOn' does not depend on any axioms
'GateA_W5_07_v2.AdmissiblePrimeWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.J_fn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.R_fn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.a_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.a_R' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.a_quot' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.hJ_lseries' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.hR_lseries' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.hR_punctured_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.hR_right_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.ha_J_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.ha_J_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.ha_R_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.ha_R_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.ha_quot_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.ha_quot_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.hconv_J_eq_R_mul_quot' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.hquot_lseries' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.ConvergentQuotientChannel.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.CharAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.L_shiftedTwist' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.L_untwisted' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.hchar_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.hcond_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.hprim_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.hshifted_euler_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.hshifted_right_holo' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.huntwisted_euler_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.huntwisted_right_holo' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.DegreeThreeTwistSystem.twistedConductor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.charpoly_pα_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.charpoly_qα' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.hdeg12' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.hnorm_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.hp' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.hpq_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.hpα_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.hpα_monic' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.hq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.hqα_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.hqα_monic' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.hα_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.p' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.q' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GRHFreeF12ReciprocityCert.α' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.badPrime' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.deg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.hconst_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.hdeg_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.hinf_nonunit' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.hram_deg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.hunram_deg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.localPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.GenuineEulerPacket.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.InShiftedCoprimeFamily' does not depend on any axioms
'GateA_W5_07_v2.IsArchiveArtinBackedPacket' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.IsArchiveArtinBackedPacket._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.J_pkt' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.P_pkt' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.Q_pkt' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.R_pkt' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.chi3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.frobClass' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hQ_ne_R_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hbad_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hbad_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hbad_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hbad_R' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hbad_chi3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hbrauer_J_eq_R_chi3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hbrauer_J_sq_eq_PQR' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hdeg_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hdeg_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hdeg_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hdeg_R' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hdeg_chi3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hfrob_47' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hfrob_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hfrob_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hinf_order5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hram_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hram_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hram_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hram_R' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hram_chi3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hunram_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hunram_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hunram_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hunram_R' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.hunram_chi3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.PacketDecomp.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.cancelBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.genuine' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hcancel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hgenuine_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hgenuine_holo' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hkernel_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hpole_detected' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hpole_residue' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hpole_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hres_pole_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hresidue_lower_on_genuine' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hs₀_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hw_adm' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hη_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.hσ_conv_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.kernelSensitivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.poleBearing' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.res_pole' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.w' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.η' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.QuotientPoleDetectorSpec.σ_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.SatisfiesAbsoluteH5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.SatisfiesFiniteCutoffH5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.SatisfiesRelativeH5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.SpectrumFlipSeparatesPair' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.Target_W5_07_ArchiveERHAndArtinBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.Target_W5_07_ConverseAndTwinBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.Target_W5_07_GRHFreeF12Reciprocity' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.Target_W5_07_GRHFreeF12Reciprocity._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3ConjTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3ConjTrace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3ConjTrace.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3ConjTrace.eq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3ConjTrace.eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3ConjTrace.eq_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3Trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3Trace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3Trace.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3Trace.eq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3Trace.eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Chi3Trace.eq_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5CubicEuler' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5CubicEuler.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho4Poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho4Poly._proof_1' depends on axioms: [propext]
'GateA_W5_07_v2.a5Rho4Poly.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho4Poly.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho4Poly.eq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho4Poly.eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho4Poly.eq_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho5Poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho5Poly._proof_1' depends on axioms: [propext]
'GateA_W5_07_v2.a5Rho5Poly.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho5Poly.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho5Poly.eq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho5Poly.eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.a5Rho5Poly.eq_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.astraDirtyCompositeWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.astraDirtyCompositeWeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.evenA5F12Poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.evenA5F12Poly._proof_1' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5F12Poly._proof_10' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5F12Poly._proof_11' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5F12Poly._proof_12' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5F12Poly._proof_2' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5F12Poly._proof_3' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5F12Poly._proof_4' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5F12Poly._proof_5' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5F12Poly._proof_6' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5F12Poly._proof_7' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5F12Poly._proof_8' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5F12Poly._proof_9' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5QuinticPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.evenA5QuinticPoly._proof_1' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5QuinticPoly._proof_2' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5QuinticPoly._proof_3' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5QuinticPoly._proof_4' depends on axioms: [propext]
'GateA_W5_07_v2.evenA5RamifiedPrime' does not depend on any axioms
'GateA_W5_07_v2.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.goldenRatioC' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.goldenRatioC._proof_1' depends on axioms: [propext]
'GateA_W5_07_v2.goldenRatioC._proof_2' depends on axioms: [propext]
'GateA_W5_07_v2.goldenRatioC.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.indexZeroOnlyWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.indexZeroOnlyWeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.instDecidableEqA5FrobClass' does not depend on any axioms
'GateA_W5_07_v2.instDecidableEqA5FrobClass._proof_1' does not depend on any axioms
'GateA_W5_07_v2.instDecidableEqA5FrobClass._proof_2' does not depend on any axioms
'GateA_W5_07_v2.instReprA5FrobClass' does not depend on any axioms
'GateA_W5_07_v2.instReprA5FrobClass.repr' does not depend on any axioms
'GateA_W5_07_v2.instReprA5FrobClass.repr.match_1' does not depend on any axioms
'GateA_W5_07_v2.offCenterFEFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.offCenterFEFactor._proof_1' depends on axioms: [propext]
'GateA_W5_07_v2.primeIdealClass' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.primeIdealClass._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.primeWeightedTwistSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.primeWeightedTwistSum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.primeWeightedTwistSum_eq_prime_filter_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.rejects_astra_blind_pole_detector' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.rejects_astra_blind_pole_detector.match_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.rejects_astra_composite_and_zero_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.rejects_astra_empty_and_unit_twist_systems' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.rejects_astra_scalar_and_repeated_packets' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.rejects_astra_scalar_and_repeated_packets._proof_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.shiftedConverseBaseConductor' does not depend on any axioms
'GateA_W5_07_v2.stub_falsifier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.stub_satisfier_check._proof_1_1' depends on axioms: [propext, Quot.sound]
'GateA_W5_07_v2.stub_satisfier_check._proof_1_5' depends on axioms: [propext, Quot.sound]
'GateA_W5_07_v2.stub_satisfier_check._proof_1_6' depends on axioms: [propext, Quot.sound]
'GateA_W5_07_v2.stub_satisfier_check._proof_1_7' depends on axioms: [propext, Quot.sound]
'GateA_W5_07_v2.stub_satisfier_check._proof_1_8' depends on axioms: [propext, Quot.sound]
'GateA_W5_07_v2.stub_satisfier_check._simp_1_3' depends on axioms: [propext]
'GateA_W5_07_v2.stub_satisfier_check._simp_1_4' depends on axioms: [propext]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5CubicEuler_c5B_ne_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5CubicEuler_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5CubicEuler_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5CubicEuler_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5CubicEuler_ne_one._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5CubicEuler_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5CubicEuler_ne_zero._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5Rho4Poly_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5Rho4Poly_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5Rho4Poly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5Rho4Poly_ne_zero._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5Rho5Poly_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5Rho5Poly_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5Rho5Poly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.a5Rho5Poly_ne_zero._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.instReprA5FrobClass.repr.match_1.eq_1' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.instReprA5FrobClass.repr.match_1.eq_2' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.instReprA5FrobClass.repr.match_1.eq_3' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.instReprA5FrobClass.repr.match_1.eq_4' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.instReprA5FrobClass.repr.match_1.eq_5' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.instReprA5FrobClass.repr.match_1.splitter' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelFrobClass' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelFrobClass.eq_1' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_11' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_13' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_18' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_19' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_2' depends on axioms: [propext, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_23' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_24' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_25' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_26' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_27' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_28' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_29' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_3' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_30' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_31' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_32' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_33' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_34' does not depend on any axioms
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_36' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_37' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_38' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_39' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_4' depends on axioms: [propext, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_40' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_41' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_42' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_43' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_44' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_45' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_46' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_47' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_48' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_49' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_5' depends on axioms: [propext, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_50' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_51' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_52' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_53' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_54' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_55' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_56' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_57' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_58' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_6' depends on axioms: [propext, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_7' depends on axioms: [propext, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_8' depends on axioms: [propext, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._proof_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.modelPacketDecomp._simp_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.one_sub_X_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.one_sub_X_pow_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.0.GateA_W5_07_v2.one_sub_X_pow_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

<details>
<summary>GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2 · all 139 stored-declaration axiom results</summary>

```text
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.e8Roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.hdisconnected_from_anticanonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.he8_neg_def' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.he8_offdiag_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.he8_self_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.he8_unimodular' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.hhodge_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.hnegK_deg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.hpic_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.negK' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.picMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.DisconnectedE8WeakDelPezzoSpec.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain.below' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain.below.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain.below.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain.below.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain.below.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain.brecOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.HolomorphicDiscChain.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.IntrinsicSmoothLocusZeroDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.IsKummerBadOrbifoldDeletion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.IsKummerGoodOrbifoldDeletion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.IsKummerGoodOrbifoldDeletion._proof_1' depends on axioms: [propext]
'GateA_W5_08_v2.MatchesAstraBadSignature' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.MatchesAstraBadSignature._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.U' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.hN_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.hU_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.hlocal_holo_curve' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.kobayashiDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADEComplexModel.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.H' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.adeRoots' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.hH_big' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.hH_contracts_ade' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.hade_neg_def' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.hade_offdiag_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.hade_self_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.hhodge_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.hk_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.hns_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.hρ_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.hρ_le_twenty' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.isEnriquesQuotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.k' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.nsMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.NonAffineK3ADELatticeSpec.ρ' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.SmoothLocusZeroDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.SmoothLocusZeroDistPair' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.Target_W5_08_ArchiveConeEntireCurveObstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.Target_W5_08_FullArrow_R8' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.Target_W5_08_FullArrow_R9' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.Target_W5_08_LeakFreeZeroDistAndKummerCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.Target_W5_08_UnconditionalPlaneGenus' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.archiveChain_of_entireCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.holomorphicDiscChain_length_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.holomorphicDisc_into_pair_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.holomorphicDisc_into_pair_const._simp_1_1' depends on axioms: [propext]
'GateA_W5_08_v2.holomorphicDisc_into_pair_const._simp_1_2' depends on axioms: [propext]
'GateA_W5_08_v2.holomorphicDisc_into_pair_const._simp_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.kobayashiDiscPseudodist' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.kobayashiDiscPseudodist.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.kobayashiDiscPseudodist_eq_zero_of_entireCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.kobayashiDiscPseudodist_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.kobayashiDiscPseudodist_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.latticePairing' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.latticePairing.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.not_archiveHyperbolicModulo_of_nonradial_entireCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.puncturedC2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.rejects_astra_two_point_discrete_countermodel' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.rejects_astra_two_point_discrete_countermodel._simp_1_2' depends on axioms: [propext]
'GateA_W5_08_v2.rejects_astra_two_point_discrete_countermodel._simp_1_3' depends on axioms: [propext]
'GateA_W5_08_v2.rejects_astra_two_point_discrete_countermodel.match_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.rejects_astra_two_positive_directions_lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.rejects_astra_two_positive_directions_lattice._proof_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_falsifier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_falsifier_check._simp_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_falsifier_check._simp_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_falsifier_check._simp_1_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_falsifier_check.match_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_satisfier_check._proof_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_satisfier_check._proof_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_satisfier_check._proof_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_satisfier_check._simp_1_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_satisfier_check._simp_1_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_satisfier_check._simp_1_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.0.GateA_W5_08_v2.exists_poincare_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

<details>
<summary>Wave14_Front1_Diophantine_Formal · all 56 stored-declaration axiom results</summary>

```text
'Wave14Front1.Hβ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.Hβ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.Pα' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.Pα._proof_1' depends on axioms: [propext]
'Wave14Front1.Pα.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.Pβ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.Pβ._proof_1' depends on axioms: [propext]
'Wave14Front1.Pβ._proof_2' depends on axioms: [propext]
'Wave14Front1.Pβ._proof_3' depends on axioms: [propext]
'Wave14Front1.Pβ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.Qα' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.Qα.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.Qβ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.Qβ._proof_1' depends on axioms: [propext]
'Wave14Front1.Qβ._proof_2' depends on axioms: [propext]
'Wave14Front1.Qβ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.balanced_factor_ratio_ge_24_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.balanced_factor_ratio_ge_24_7._proof_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.balanced_ratio_counterexample_without_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.balanced_ratio_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.cubic_floor_exists_counterexample_without_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.cubic_floor_exists_counterexample_without_irreducible._proof_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.cubic_floor_exists_counterexample_without_irreducible._proof_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.cubic_floor_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.cubic_floor_exists_nontrivial_satisfier._proof_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.cubic_floor_exists_nontrivial_satisfier._proof_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.cubic_floor_exists_nontrivial_satisfier._proof_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.cubic_floor_exists_nontrivial_satisfier._simp_1_1' depends on axioms: [propext]
'Wave14Front1.fα' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.fα._proof_1' depends on axioms: [propext]
'Wave14Front1.fα.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.fβ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.fβ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.halley_plastic_exists_counterexample_without_key_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.halley_plastic_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.halley_plastic_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.halley_pure_exists_counterexample_without_key_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.halley_pure_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.halley_pure_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.irreducible_cubic_degree_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.irreducible_cubic_pow_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.irreducible_cubic_pow_dvd._proof_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.irreducible_cubic_pow_dvd._proof_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.irreducible_cubic_pow_dvd._simp_1_1' depends on axioms: [propext]
'Wave14Front1.rational_gap_exists_counterexample_without_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.rational_gap_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.rational_gap_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.rational_gap_lower_bound._proof_1_1' depends on axioms: [propext, Quot.sound]
'Wave14Front1.rational_gap_lower_bound._proof_1_2' depends on axioms: [propext, Quot.sound]
'Wave14Front1.rational_gap_lower_bound._simp_1_3' depends on axioms: [propext]
'Wave14Front1.rational_gap_lower_bound._simp_1_4' depends on axioms: [propext]
'Wave14Front1.rational_gap_lower_bound._simp_1_5' depends on axioms: [propext]
'Wave14Front1.rational_gap_lower_bound._simp_1_6' depends on axioms: [propext]
'Wave14Front1.rational_gap_lower_bound._simp_1_7' depends on axioms: [propext]
'Wave14Front1.rational_gap_lower_bound._simp_1_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave14Front1.rational_gap_lower_bound._simp_1_9' depends on axioms: [propext]
```

</details>

<details>
<summary>Positive controls · ten archive endpoints and an indirect reference</summary>

```text
CONTROL|AbcInequalityRelative.statement
'AbcInequalityRelative.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
CONTROL|EffectiveMordellSharp.statement
'EffectiveMordellSharp.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
CONTROL|EffectiveRoth.statement
'EffectiveRoth.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
CONTROL|ArtinHolomorphy.statement
'ArtinHolomorphy.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
CONTROL|ExtendedRiemannHypothesis.statement
'ExtendedRiemannHypothesis.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
CONTROL|MordellPlaneCurves.statement
'MordellPlaneCurves.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
CONTROL|EffectiveMordell.statement
'EffectiveMordell.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
CONTROL|UniformBombieriLang.statement
'UniformBombieriLang.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
CONTROL|UniformMordellCount.statement
'UniformMordellCount.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
CONTROL|BombieriLangHeights.statement
'BombieriLangHeights.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
PATHCONTROL|[EffectiveRoth.statement]
'indirectAuditControl' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

</details>

## Reproducible scratch exhibits

The **13 v2 audit modules** below contain **78 named proofs** and **235 stored declarations**. Each compiled against the frozen inputs and passed `leanchecker -v`. Every stored declaration passed the same axiom and archive-endpoint checks. These counts are independent of the 13 historical v1 modules. The analytic and arithmetic theorems in these blocks are evidence for the audit. The open arithmetic and geometric claims identified above retain their stated proof obligations.

For reproduction, save the source blocks using the displayed filenames in one scratch directory on the Lean search path. Compile in table order with `lean -j2 --root=. -o Module.olean Module.lean`. With physical paths on `LEAN_PATH`, run `leanchecker -v Module`. The two final scan drivers cover the original ten v2 probes and the three follow-up probes respectively. The drivers' positive controls deliberately refer to archived placeholders and are outside the candidate/probe census.

| Module | Named proofs | Stored declarations | Compile warnings | Compile / replay rc | Source SHA-256 |
|---|---:|---:|---:|---|---|
| `ForgePoly` | 8 | 20 | 35 | 0 / 0 | `5734277108fe2c73346e4d922428627b1c30629c26d756b9b053b08d7a0fec40` |
| `ForgeRound` | 1 | 1 | 0 | 0 / 0 | `670adcfa78cd66c618a9879598641a60b78c7030c3181d43875cb3ed16d5d832` |
| `ForgeSystem` | 2 | 5 | 0 | 0 / 0 | `474e1a5b22f4fff436ff2d16a72cdf8395abee1b95c7895a6f267b3cb083a04a` |
| `Core05` | 12 | 27 | 0 | 0 / 0 | `68b89f4e7952884303fb8b95851ed7b6d4a86441ad8f3356d710bf849c75fc61` |
| `PoleTest` | 6 | 48 | 1 | 0 / 0 | `b8efe7e39540f427e6f6de747f810b1d7f20a694258afebd5d58efd61ba2af27` |
| `ZeroPole` | 4 | 33 | 1 | 0 / 0 | `d51642eeb2ae76f5d80bfa1de7eeb19c91910d2dd44737351f5e032e4b0f1cfc` |
| `TwistTest` | 9 | 30 | 5 | 0 / 0 | `13d75169432021a979ab1c1f9db24235ed62189dc1a0f263428188b82b345727` |
| `DiscTest` | 8 | 21 | 1 | 0 / 0 | `f466fee8be14c04f6eb6f204170a09100dd9793e5307fed32b7bacaab615b4d8` |
| `GeomCore` | 10 | 13 | 1 | 0 / 0 | `63899d342bc17773feb987ba143c07b227387e2dfcfaff8060ec7c370a0356b1` |
| `HelperTest` | 7 | 17 | 12 | 0 / 0 | `c3b9e2994336c80db0a6713ada91a3a274c81b51d86072cbd2ce9035cb40545c` |
| `BoundaryTest` | 2 | 3 | 0 | 0 / 0 | `22f0afab5788c207ff56318e4d5e87dc5b0712f2cdbbb8e8b8c5e8093e209d22` |
| `Precision` | 5 | 11 | 0 | 0 / 0 | `d46d995e9f02465d6be7081f5de8d564a079b390f30f2c30737c4f2ad26dd0a0` |
| `HodgeAndGerms` | 4 | 6 | 0 | 0 / 0 | `c104a86e29ab796c8153ab55b91421159b4279ab197f15454a046e7e50bbd20c` |

<details>
<summary>ForgePoly.lean</summary>

```lean
import GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2
open GateA_W5_05_v2 MvPolynomial
noncomputable section
namespace CForge
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def P : MvPolynomial (Fin 4) ℤ :=
  (X 0-X 1)*(X 0-X 2)+(X 0-X 3)*(X 1-X 2)
def rr : Fin 4 → ℕ := ![2,1,1,1]
def ex (i j : Fin 4) : Fin 4 →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
def E : Fin 5 → Fin 4 →₀ ℕ := ![ex 0 0,ex 0 2,ex 1 2,ex 1 3,ex 2 3]
def A : Fin 5 → ℤ := ![1,-2,1,-1,1]

lemma mono (i j : Fin 4) (v : ℤ) :
    monomial (ex i j) v = C v * X i * X j := by
  simp only [ex, X, C_mul_monomial, monomial_mul_monomial, mul_one]
lemma terms : P = ∑ k : Fin 5, monomial (E k) (A k) := by
  simp [Fin.sum_univ_succ, E, A, mono, P]
  ring
lemma Ex_inj : Function.Injective E := by
  intro i j h
  have a := congrArg (fun e : Fin 4 →₀ ℕ => (e 0,e 1,e 2,e 3)) h
  clear h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [E,ex,Finsupp.single_apply] at a
lemma supp (k : Fin 5) : E k ∈ P.support := by
  rw [mem_support_iff,terms,coeff_sum]
  simp only [coeff_monomial, Ex_inj.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  fin_cases k <;> decide
lemma degrees (i : Fin 4) : P.degreeOf i = rr i := by
  apply le_antisymm
  · apply degreeOf_le_iff.mpr
    intro m hm
    by_contra hh
    have none : ∀ k : Fin 5, E k ≠ m := by
      rintro k rfl
      fin_cases i <;> fin_cases k <;> simp_all [E, ex, rr, Finsupp.single_apply]
    rw [mem_support_iff,terms,coeff_sum] at hm
    simp [coeff_monomial,none] at hm
  · fin_cases i
    all_goals first
      | exact (by simpa [rr,E,ex,Finsupp.single_apply] using monomial_le_degreeOf (0:Fin 4) (supp 0))
      | exact (by simpa [rr,E,ex,Finsupp.single_apply] using monomial_le_degreeOf (1:Fin 4) (supp 2))
      | exact (by simpa [rr,E,ex,Finsupp.single_apply] using monomial_le_degreeOf (2:Fin 4) (supp 2))
      | exact (by simpa [rr,E,ex,Finsupp.single_apply] using monomial_le_degreeOf (3:Fin 4) (supp 3))
lemma pnz : P ≠ 0 := by
  intro h
  have hd := degrees 0
  simp [h,rr] at hd
lemma noDiff : ¬ IsDivisibleByLinearDiff P := by
  rintro ⟨i,j,c,hij,Q,he⟩
  fin_cases i <;> fin_cases j
  · exact hij rfl
  ·
    have h0 := congrArg (MvPolynomial.eval (![c,(0),(-1),(-1)] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![c,(0),(0),(0)] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![c,(0),(1),(1)] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  ·
    have h0 := congrArg (MvPolynomial.eval (![c,(-1),(0),(-1)] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![c,(0),(0),(0)] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![c,(1),(0),(1)] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  ·
    have h0 := congrArg (MvPolynomial.eval (![c,(-1),(-1),(0)] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![c,(0),(0),(0)] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![c,(1),(1),(0)] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  ·
    have h0 := congrArg (MvPolynomial.eval (![(0),c,(-1),(-1)] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![(0),c,(0),(0)] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![(0),c,(1),(1)] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  · exact hij rfl
  ·
    have h0 := congrArg (MvPolynomial.eval (![(-1),c,(0),(0)] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![(0),c,(0),(0)] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![(1),c,(0),(0)] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  ·
    have h0 := congrArg (MvPolynomial.eval (![(-1),c,(0),(0)] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![(0),c,(0),(0)] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![(1),c,(0),(0)] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  ·
    have h0 := congrArg (MvPolynomial.eval (![(0),(-1),c,(-1)] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![(0),(0),c,(0)] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![(0),(1),c,(1)] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  ·
    have h0 := congrArg (MvPolynomial.eval (![(-1),(0),c,(0)] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![(0),(0),c,(0)] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![(1),(0),c,(0)] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  · exact hij rfl
  ·
    have h0 := congrArg (MvPolynomial.eval (![(-1),(0),c,(0)] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![(0),(0),c,(0)] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![(1),(0),c,(0)] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  ·
    have h0 := congrArg (MvPolynomial.eval (![(0),(-1),(-1),c] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![(0),(0),(0),c] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![(0),(1),(1),c] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  ·
    have h0 := congrArg (MvPolynomial.eval (![(-1),(0),(0),c] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![(0),(0),(0),c] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![(1),(0),(0),c] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  ·
    have h0 := congrArg (MvPolynomial.eval (![(-1),(0),(0),c] : Fin 4 → ℚ)) he
    have h1 := congrArg (MvPolynomial.eval (![(0),(0),(0),c] : Fin 4 → ℚ)) he
    have h2 := congrArg (MvPolynomial.eval (![(1),(0),(0),c] : Fin 4 → ℚ)) he
    simp [P] at h0 h1 h2 <;> first | (subst c; norm_num at *) | nlinarith only [h0,h1,h2]
  · exact hij rfl
lemma arch (u : Fin 4 → ℝ) (γ : ℝ) :
    |aeval u P| ≤ 4 * ∑ i, |u i - γ| ^ (2:ℕ) := by
  simp only [P,map_add,map_mul,map_sub,aeval_X]
  calc
    _ ≤ |(u 0-u 1)*(u 0-u 2)| + |(u 0-u 3)*(u 1-u 2)| := abs_add_le _ _
    _ ≤ _ := by
      simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one, sq_abs]
      have bd (x y : ℝ) : |x*y| ≤ (x^2+y^2)/2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
      have diff (x y : ℝ) : (x-y)^2 ≤ 2*((x-γ)^2+(y-γ)^2) := by
        nlinarith [sq_nonneg ((x-γ)+(y-γ))]
      change _ ≤ 4*((u 0-γ)^2+((u 1-γ)^2+((u 2-γ)^2+((u 3-γ)^2+0))))
      linarith [bd (u 0-u 1) (u 0-u 2),bd (u 0-u 3) (u 1-u 2),
        diff (u 0) (u 1), diff (u 0) (u 2), diff (u 0) (u 3), diff (u 1) (u 2),
        sq_nonneg (u 0-γ),sq_nonneg (u 1-γ),sq_nonneg (u 2-γ),sq_nonneg (u 3-γ)]
end CForge
```

</details>

<details>
<summary>ForgeRound.lean</summary>

```lean
import GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2
open GateA_W5_05_v2
noncomputable section
namespace CForge
lemma rounded (x : ℚ) (γ : ℝ) (hne : γ ≠ (x:ℝ)) (hc : |γ-(x:ℝ)| ≤ 1/4) :
    ∃ n : ℕ, ∃ u : ℚ, 1 ≤ n ∧ u ≠ x ∧
      (n:ℝ)^2 * ((x:ℝ)-(u:ℝ))^2 = 1 ∧
      (n:ℝ)*|(u:ℝ)-γ| ≤ 1/8 ∧ (n:ℝ)*|γ-(x:ℝ)| ≤ 9/8 := by
  let δ := γ-(x:ℝ)
  have hd : δ ≠ 0 := sub_ne_zero.mpr hne
  let k : ℤ := round δ⁻¹
  have hb0 := mul_le_mul_of_nonneg_right (abs_sub_round δ⁻¹) (abs_nonneg δ)
  have hprod : (δ⁻¹-(k:ℝ))*δ = 1-(k:ℝ)*δ := by rw [sub_mul,inv_mul_cancel₀ hd]
  have hb : |1-(k:ℝ)*δ| ≤ 1/8 := by
    rw [← abs_mul, hprod] at hb0
    change |δ| ≤ 1/4 at hc
    linarith
  have hk : k ≠ 0 := by rintro hz; simp [hz] at hb; norm_num at hb
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hkQ : (k:ℚ) ≠ 0 := by exact_mod_cast hk
  let u : ℚ := x+(k:ℚ)⁻¹
  have hu : (u:ℝ) = (x:ℝ)+(k:ℝ)⁻¹ := by simp [u]
  have hu1 : (k:ℝ)*((u:ℝ)-γ) = 1-(k:ℝ)*δ := by
    rw [hu]; dsimp [δ]; field_simp; ring
  have hu2 : (k:ℝ)*((x:ℝ)-(u:ℝ)) = -1 := by rw [hu]; field_simp; ring
  have hn : (k.natAbs:ℝ) = |(k:ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs k, Int.cast_natCast]
  refine ⟨k.natAbs,u, Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk), ?_, ?_, ?_, ?_⟩
  · simpa [u] using (inv_ne_zero hkQ)
  · rw [hn,sq_abs,← mul_pow,hu2]; norm_num
  · rw [hn,← abs_mul,hu1]; exact hb
  · rw [hn,← abs_mul]
    have hh := abs_le.mp hb
    change |(k:ℝ)*δ| ≤ 9/8
    rw [abs_le]; constructor <;> linarith [hh.1,hh.2]
end CForge
```

</details>

<details>
<summary>ForgeSystem.lean</summary>

```lean
import ForgePoly
import ForgeRound
open GateA_W5_05_v2 MvPolynomial
noncomputable section
namespace CForge
set_option maxHeartbeats 1800000

theorem counterfeit {f : Polynomial ℤ} {γ μ₀ μ c : ℝ} {Q : ℕ}
    (hc : IsIrreducibleCubicRoot f γ) (hμ : 2 ≤ μ) (hb : μ < μ₀)
    (hQ : 1 ≤ Q) (hc0 : 0 < c)
    (gain : ∀ p : ℤ, ∀ q : ℕ, Q ≤ q → c/(q:ℝ)^μ < |γ-(p:ℝ)/(q:ℝ)|) :
    Nonempty (MultiOrbitCubicSystem f γ μ₀) := by
  classical
  let c' : ℝ := min (1/4) (c/4)
  refine ⟨{ hcubic := hc, q₀ := Q, hq₀_pos := hQ, μ := μ, c := c',
            hc_pos := lt_min (by norm_num) (by positivity), hc_le_quarter := min_le_left _ _,
            hμ_ge_two := hμ, hμ_lt_base := hb, datumAt := ?_ }⟩
  intro p q hq hclose
  apply Classical.choice
  let x : ℚ := (p:ℚ)/(q:ℚ)
  have hx : (x:ℝ) = (p:ℝ)/(q:ℝ) := by simp [x]
  have hqp : 0 < q := by omega
  obtain ⟨n,u,hn,hux,hInt,hAux,hscale⟩ := rounded x γ (cubic_root_ne_rat hc x) (by simpa [hx] using hclose)
  let v := u.den * n^2
  let b : ℤ := u.num * (n:ℤ)^2
  have hn0 : n ≠ 0 := by omega
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hv : 0 < v := Nat.mul_pos u.pos (pow_pos (by omega) 2)
  have hbu : (b:ℚ)/(v:ℚ) = u := by
    dsimp [b,v]; push_cast
    rw [mul_div_mul_right _ _ (pow_ne_zero 2 (by exact_mod_cast hn0)), Rat.num_div_den]
  have hbuR : (b:ℝ)/(v:ℝ) = (u:ℝ) := by exact_mod_cast hbu
  have huc : |(u:ℝ)-γ| ≤ 1/4 := by
    have ht := mul_le_mul_of_nonneg_right hnR (abs_nonneg ((u:ℝ)-γ))
    linarith
  have hnv : n^2 ≤ v := Nat.le_mul_of_pos_left _ u.pos
  have hnv' : n^2 ≤ q^2 * (v*(v*(v*1))) := by
    apply hnv.trans
    have hfactor : 0 < q^2*(v*v) := by positivity
    have hmul := Nat.mul_le_mul_left v hfactor
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hmul
  let pv : Fin 4 → ℤ := ![p,b,b,b]
  let qv : Fin 4 → ℕ := ![q,v,v,v]
  let D : MultiOrbitCubicDatum 4 f γ := {
    hcubic := hc
    hm_ge_two := by decide
    P := P
    hP_ne_zero := pnz
    hnot_linear_diff := noDiff
    r := rr
    hr_pos := by intro i; fin_cases i <;> decide
    hdeg_exact := degrees
    hdeg_le := fun a ha i => (monomial_le_degreeOf i ha).trans (degrees i).le
    hVec := fun _ => 2
    hh_pos := fun _ => by decide
    hdiag_zero := by simp [P]
    hratio_sum_lt_three := by norm_num [rr,Fin.sum_univ_succ]
    coeffL1Budget := ∑ a ∈ P.support, |(P.coeff a : ℝ)|
    hcoeff_budget := le_rfl
    C_arch := 4
    hC_arch_pos := by norm_num
    harch_contact := fun u _ => arch u γ
    pVec := pv
    qVec := qv
    hq_pos := by intro i; fin_cases i <;> first | exact hqp | exact hv
    hcoords_near := by
      intro i
      fin_cases i <;> first | exact (by simpa [pv,qv,abs_sub_comm] using hclose) | simpa [pv,qv,hbuR] using huc
    hdistinct_from_primary := by
      intro i hi
      fin_cases i <;> first | exact (hi rfl).elim | simpa [pv,qv,hbu,x] using hux.symm
    hprimary_nonconst := by
      let U := Polynomial.C u
      have he : primaryUnivariateSpecialization P pv qv = (Polynomial.X - U)^2 := by
        simp [primaryUnivariateSpecialization,P,pv,qv,hbu,U,pow_two]
      rw [he,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C]
      decide
    heval_ne_zero := by
      simpa [P,pv,qv,hbu,x] using (mul_ne_zero (sub_ne_zero.mpr hux.symm) (sub_ne_zero.mpr hux.symm))
    denomScale := n^2
    hdenom_pos := show 0 < n^2 by positivity
    hdenom_le_prod := by simpa [rr,qv,Fin.prod_univ_succ] using hnv'
    hinteg_witness := by
      refine ⟨1,one_ne_zero,?_⟩
      simpa [P,pv,qv,hbuR,hx,pow_two] using hInt.symm
    haux_tail_small := by
      have herase : (Finset.univ.erase (0:Fin 4)) = {1,2,3} := by decide
      change (((n^2:ℕ):ℝ) * 4 * ∑ i ∈ Finset.univ.erase (0:Fin 4), |(pv i:ℝ)/(qv i:ℝ)-γ|^2) < 1/2
      rw [herase]
      have hs : ((n:ℝ)*|(u:ℝ)-γ|)^2 ≤ (1/8:ℝ)^2 :=
        pow_le_pow_left₀ (by positivity) hAux 2
      norm_num [pv,qv,hbuR]
      nlinarith [sq_abs ((u:ℝ)-γ),hs]
  }
  refine ⟨⟨4,D,rfl,rfl,?_⟩⟩
  change 2 * ((n^2:ℕ):ℝ) * 4 * (c'/(q:ℝ)^μ)^2 ≤ 1
  push_cast
  have hqμ : 0 < (q:ℝ)^μ := Real.rpow_pos_of_pos (by exact_mod_cast hqp) _
  have hg := gain p q hq
  rw [←hx] at hg
  have hl : 4*(c'/(q:ℝ)^μ) ≤ c/(q:ℝ)^μ := by
    rw [mul_div,div_le_div_iff_of_pos_right hqμ]
    linarith [min_le_right (1/4:ℝ) (c/4)]
  have nh := mul_le_mul_of_nonneg_left (le_trans hl hg.le) (by positivity : 0 ≤ (n:ℝ))
  have hbound : (n:ℝ)*(c'/(q:ℝ)^μ) ≤ 9/32 := by linarith [nh,hscale]
  have hp : 0 ≤ (n:ℝ)*(c'/(q:ℝ)^μ) := by dsimp [c']; positivity
  have hs := pow_le_pow_left₀ hp hbound 2
  nlinarith

theorem system_iff_measure {f : Polynomial ℤ} {γ μ₀ : ℝ} (h : IsIrreducibleCubicRoot f γ) :
    Nonempty (MultiOrbitCubicSystem f γ μ₀) ↔ Nonempty (EffectiveIrrationalityMeasure γ μ₀) := by
  constructor
  · rintro ⟨S⟩; exact (multiOrbitCubicSystem_sound S).2
  · rintro ⟨M⟩; exact counterfeit h M.hμ_ge_two M.hμ_lt_base (Q:=1) le_rfl M.hc_pos M.hmeasure
end CForge
```

</details>

<details>
<summary>Core05.lean</summary>

```lean
import ForgeSystem
open GateA_W5_05_v2 Polynomial
noncomputable section
namespace Single
set_option maxHeartbeats 1500000

theorem degree_floor {m : ℕ} (f : Polynomial ℤ) (P : MvPolynomial (Fin m) ℤ) (r d : Fin m → ℕ)
    (h : ℕ) (num den : Fin m → Polynomial ℚ) (hf : f.natDegree = 3)
    (hp : IsSingleRationalOrbitPullback f P r d h num den) : 3*h ≤ ∑ i, r i*d i := by
  obtain ⟨_,_,ha,hd,hn,hdiv⟩ := hp
  have low := Polynomial.natDegree_le_of_dvd hdiv hn
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_map_eq_of_injective (Int.cast_injective),hf] at low
  apply (show 3*h ≤ (clearedRationalOrbit P r num den).natDegree by simpa [mul_comm] using low).trans
  unfold clearedRationalOrbit
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a hmem
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Polynomial.natDegree_mul_le ..).trans
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow]
  have hem := ha a hmem i
  calc
    a i * (num i).natDegree + (r i-a i)*(den i).natDegree ≤
      a i * d i + (r i-a i)*d i :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (hd i).1) (Nat.mul_le_mul_left _ (hd i).2)
    _ = r i * d i := by rw [← Nat.add_mul,Nat.add_sub_of_le hem]

theorem plastic_degree : plasticCubicPoly.natDegree = 3 := by unfold plasticCubicPoly; compute_degree!
theorem pure_degree : pureCubicPoly.natDegree = 3 := by unfold pureCubicPoly; compute_degree!
theorem plastic_irred : Irreducible (plasticCubicPoly.map (Int.castRingHom ℚ)) := by
  simpa [plasticCubicPoly] using (Polynomial.X_pow_sub_X_sub_one_irreducible_rat (n:=3) (by decide))
theorem pure_irred : Irreducible (pureCubicPoly.map (Int.castRingHom ℚ)) := by
  have noCube (b : ℚ) : b^3 ≠ 2 := by
    intro h
    have e := congrArg (padicValRat 2) h
    rw [padicValRat.pow] at e
    have htwo : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < 2)
    rw [htwo] at e
    omega
  simpa [pureCubicPoly, Polynomial.C_ofNat] using (X_pow_sub_C_irreducible_of_prime (p:=3) (by decide) noCube)

theorem actual_roots : (∃ γ, IsIrreducibleCubicRoot plasticCubicPoly γ) ∧
    ∃ γ, IsIrreducibleCubicRoot pureCubicPoly γ := by
  constructor
  · let f := fun x : ℝ => x^3-x-1
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (f:=f) (by norm_num : (1:ℝ)≤2)
      (by fun_prop) (show (0:ℝ) ∈ Set.Icc (f 1) (f 2) by norm_num [f])
    exact ⟨x,plastic_degree,plastic_irred,by simpa [plasticCubicPoly,f] using hx⟩
  · let f := fun x : ℝ => x^3-2
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (f:=f) (by norm_num : (1:ℝ)≤2)
      (by fun_prop) (show (0:ℝ) ∈ Set.Icc (f 1) (f 2) by norm_num [f])
    have two_eval : aeval x (2 : Polynomial ℤ) = (2 : ℝ) := by
      rw [show (2 : Polynomial ℤ) = 1+1 by norm_num, map_add, map_one]; norm_num
    exact ⟨x,pure_degree,pure_irred,by simpa [pureCubicPoly,f,two_eval] using hx⟩

theorem plastic_budget : (∑ i ∈ plasticCubicPoly.support, |(plasticCubicPoly.coeff i : ℝ)|) = 3 := by
  have hs : plasticCubicPoly.support = {0,1,3} := by
    ext n
    simp only [Polynomial.mem_support_iff,plasticCubicPoly, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_one,Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  rw [hs]
  norm_num [plasticCubicPoly,Polynomial.coeff_sub, Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_one]

theorem single_and_roth : Target_W5_05_SingleOrbitAndArchiveRoth := by
  refine ⟨degree_floor,?_⟩
  intro hr n β hβ p q hq hscale
  have h := hr n plasticCubicPoly (by rw [plastic_degree]; decide) plastic_irred β hβ p (q:ℤ)
    (by exact_mod_cast hq) (by simpa only [plastic_degree,plastic_budget, Int.cast_natCast] using hscale)
  simpa only [Int.cast_natCast] using h

end Single
namespace V2Gap
open GateA_W5_05_v2 AbcInequalityRelative.Arithmetic.ConstantSlope

set_option maxRecDepth 4096
theorem exact_gap (A : ℝ) : ExactFixedToSlopeOneGap A := by
  intro hA
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n,hn⟩ := exists_nat_gt (1 / (A-1))
    refine ⟨n,?_⟩
    intro t ht
    have h1 : (0:ℝ) < A-1 := by linarith
    have h2 : (0:ℝ) < (t:ℝ)+1 := by positivity
    have hn' : 1/(A-1) < (t:ℝ)+1 := by
      have : (n:ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have hp : 1 < ((t:ℝ)+1)*(A-1) := (div_lt_iff₀ h1).mp hn'
    have he : 1 + 1/((t:ℝ)+1) < A := by
      have e : 1/((t:ℝ)+1) < A-1 := (div_lt_iff₀ h2).mpr (by linarith)
      linarith
    refine ⟨he,?_⟩
    rintro ⟨C,hC⟩
    let δ := A-(1+1/((t:ℝ)+1))
    have hd : 0 < δ := sub_pos.mpr he
    obtain ⟨rad,h⟩ := exists_gt (max 0 (C/δ))
    have hrad := lt_of_le_of_lt (le_max_left _ _) h
    have hlt := (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right _ _) h)
    dsimp [δ] at hlt
    nlinarith [hC rad hrad]
  · intro h t
    exact ⟨_,_,_,h t⟩
  · intro h t
    exact ⟨_,_,h t⟩


lemma cover_iff : Target_W5_05_CoverConservationAndSlopeGap ↔
    RadicalDiscriminantConservation ∧ ZeroCoverSiegelFixedSlopeAbc := by
  refine ⟨fun h => ⟨h.2.1,h.2.2.1⟩, fun h => ⟨exact_gap,h.1,h.2,?_⟩⟩
  intro D h h'
  exact rejects_astra_cover_exploits.2.2.2.2.1 ⟨D,h,h'⟩
end V2Gap
namespace ArchiveReuse
theorem from_archive {f : Polynomial ℤ} {γ μ₀ : ℝ}
    (hr : EffectiveRoth.Statement) (hc : IsIrreducibleCubicRoot f γ)
    (hb : (9:ℝ)/4 < μ₀) : Nonempty (MultiOrbitCubicSystem f γ μ₀) := by
  let T : ℝ := (EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold f.natDegree 3 : ℝ) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|))
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp T)
  have hnpos : 0 < n := by exact_mod_cast (Real.exp_pos T).trans hn
  apply CForge.counterfeit hc (μ:=9/4) (c:=1) (by norm_num) hb hnpos (by norm_num)

  intro p q hq
  have hscale : T ≤ Real.log (q:ℝ) := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast hnpos.trans_le hq)).2
    exact hn.le.trans (by exact_mod_cast hq)
  have h := hr 3 f (by rw [hc.1]; decide) hc.2.1 γ hc.2.2 p (q:ℤ)
    (by exact_mod_cast hnpos.trans_le hq) (by simpa only [Int.cast_natCast] using hscale)
  norm_num at h ⊢
  simpa [Real.rpow_neg (by positivity : (0:ℝ) ≤ q), one_div] using h


theorem both (hr : EffectiveRoth.Statement) :
    Target_W5_05_PlasticCubicBreakthrough ∧ Target_W5_05_PureCubicBreakthrough := by

  constructor
  · intro γ hc
    obtain ⟨S⟩ := from_archive hr hc (μ₀ := bugeaudGyoryPlasticBaselineExp)
      (by norm_num [bugeaudGyoryPlasticBaselineExp,bugeaudGyoryPlasticC])
    exact ⟨⟨S⟩,S.μ,S.hμ_ge_two,S.hμ_lt_base,(multiOrbitCubicSystem_sound S).1⟩
  · intro γ hc
    obtain ⟨S⟩ := from_archive hr hc (μ₀ := voutierPureBaselineExp) (by norm_num [voutierPureBaselineExp])
    exact ⟨⟨S⟩,S.μ,S.hμ_ge_two,S.hμ_lt_base,(multiOrbitCubicSystem_sound S).1⟩
end ArchiveReuse
```

</details>

<details>
<summary>PoleTest.lean</summary>

```lean
import GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2
open GateA_W5_07_v2 Filter Topology
noncomputable section
namespace PoleTest
def oneSeq (n : ℕ) : ℂ := if n = 0 then 0 else 1
def mixed : ℕ → ℂ := (2:ℂ)⁻¹ • (oneSeq + LSeries.delta)
def H (s : ℂ) : ℂ := (2:ℂ)⁻¹ * (riemannZeta s + 1)
def spliced (s : ℂ) : ℂ := if 2 < s.re then H s else 1
lemma oneSum (s : ℂ) (hs : 1 < s.re) : LSeriesHasSum oneSeq s (riemannZeta s) :=
  (LSeriesHasSum_congr s (riemannZeta s) (fun {n} hn => by simp [oneSeq,hn])).mpr (LSeriesHasSum_one hs)
lemma deltaSum (s : ℂ) : LSeriesHasSum LSeries.delta s 1 := by
  rw [LSeriesHasSum]
  convert hasSum_ite_eq (1:ℕ) (1:ℂ) using 1
  ext n; exact LSeries.term_delta s n
lemma mixedSum (s : ℂ) (hs : 1 < s.re) : LSeriesHasSum mixed s (H s) := by
  exact (((oneSum s hs).add (deltaSum s)).smul (2:ℂ)⁻¹)
def channel (a : ℕ → ℂ) (J : ℂ → ℂ) (ha0 : a 0 = 0) (ha1 : a 1 = 1)
    (h : ∀ s : ℂ, 2 < s.re → LSeriesHasSum a s (J s)) : ConvergentQuotientChannel 2 1 2 where
  J_fn := J
  R_fn := fun _ => 1
  hR_punctured_ne := Eventually.of_forall (fun _ => one_ne_zero)
  hR_right_ne := fun _ _ => one_ne_zero
  a_J := a
  a_R := LSeries.delta
  a_quot := a
  ha_J_zero := ha0
  ha_R_zero := by simp [LSeries.delta]
  ha_quot_zero := ha0
  ha_J_one := ha1
  ha_R_one := by simp [LSeries.delta]
  ha_quot_one := ha1
  hconv_J_eq_R_mul_quot := by
    intro n h1 h2; interval_cases n
    · simp [LSeries.delta]
    · rw [show Nat.divisors 2 = {1,2} by decide]; simp [LSeries.delta]
  hJ_lseries := h
  hR_lseries := fun s _ => deltaSum s
  hquot_lseries := fun s hs => by simpa using h s hs
def G : ConvergentQuotientChannel 2 1 2 :=
  channel mixed spliced (by norm_num [mixed,oneSeq,LSeries.delta]) (by norm_num [mixed,oneSeq,LSeries.delta])
    (fun s hs => by simpa [spliced,hs] using mixedSum s (by linarith))
def R : ConvergentQuotientChannel 2 1 2 :=
  channel oneSeq riemannZeta (by simp [oneSeq]) (by simp [oneSeq]) (fun s hs => oneSum s (by linarith))
lemma near_one : spliced =ᶠ[𝓝 (1:ℂ)] fun _ => 1 := by
  filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
    (show (1:ℂ) ∈ {z:ℂ | z.re < 2} by change (1:ℂ).re < 2; norm_num)] with z hz
  exact if_neg (not_lt_of_ge (show z.re < 2 from hz).le)
lemma forced_zero {B : ℕ} {s₀ : ℂ} (D : QuotientPoleDetectorSpec B s₀) {r : ℂ}
    (hr : Tendsto (fun z : ℂ => (z-s₀)*(D.genuine.J_fn z/D.genuine.R_fn z))
         (nhdsWithin s₀ ({s₀}ᶜ)) (𝓝 r)) : r = 0 := by
  have hc := (continuousAt_id.sub (continuousAt_const (y:=s₀))).mul D.hgenuine_holo.continuousAt
  have he : Tendsto (fun z : ℂ => (z-s₀)*(D.genuine.J_fn z/D.genuine.R_fn z)) (nhdsWithin s₀ ({s₀}ᶜ)) (𝓝 (0:ℂ)) := by
    simpa [Pi.mul_def,Pi.sub_def] using (hc.continuousWithinAt (s := ({s₀}ᶜ))).tendsto
  exact tendsto_nhds_unique hr he
def D : QuotientPoleDetectorSpec 2 1 where
  hs₀_half := by norm_num
  σ_conv := 2
  hσ_conv_ge_one := by norm_num
  w n := if n=2 then 1 else 0
  hw_adm := stub_satisfier_check.1
  η _ := 1
  hη_unit := fun _ _ => norm_one
  genuine := G
  poleBearing := R
  hgenuine_holo := by
    change DifferentiableAt ℂ (fun z => spliced z / 1) 1
    simp only [div_one]
    exact (differentiableAt_const (1:ℂ)).congr_of_eventuallyEq near_one
  res_pole := 1
  hres_pole_ne := one_ne_zero
  hpole_residue := by simpa [R,channel] using riemannZeta_residue_one
  kernelSensitivity := 1
  hkernel_pos := by norm_num
  cancelBound := 1/2
  hcancel_nonneg := by norm_num
  hgenuine_cancel := by norm_num [G,channel,primeWeightedTwistSum,Finset.sum_range_succ,mixed,LSeries.delta,oneSeq,norm_inv]
  hresidue_lower_on_genuine := by
    intro r hr
    have he := (continuousAt_id.sub (continuousAt_const (y:=(1:ℂ)))).tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (1:ℂ) ({1}ᶜ) ≤ 𝓝 1)
    have hz : Tendsto (fun z : ℂ => (z-1)*(G.J_fn z/G.R_fn z)) (nhdsWithin 1 ({1}ᶜ)) (𝓝 0) := by
      apply Tendsto.congr' _ (show Tendsto (fun z : ℂ => z-1) _ (𝓝 0) by simpa [Pi.sub_def] using he)
      filter_upwards [near_one.filter_mono nhdsWithin_le_nhds] with z h
      simp [G,channel,h]
    rw [tendsto_nhds_unique hr hz]; simp
  hpole_separation := by norm_num
  hpole_detected := by norm_num [R,channel,oneSeq,primeWeightedTwistSum,Finset.sum_range_succ]

theorem hidden_pole :
    (∀ s : ℂ, 2 < s.re → D.genuine.J_fn s / D.genuine.R_fn s = H s) ∧
    Tendsto (fun z : ℂ => (z-1)*H z) (nhdsWithin 1 ({1}ᶜ)) (𝓝 ((2:ℂ)⁻¹)) ∧
    (D.genuine.J_fn =ᶠ[𝓝 (1:ℂ)] fun _ => 1) := by
  refine ⟨fun s hs => by simp [D,G,channel,spliced,hs],?_,near_one⟩
  have hlin : Tendsto (fun z : ℂ => z-1) (nhdsWithin 1 ({1}ᶜ)) (𝓝 0) := by
    simpa [Pi.sub_def] using ((continuousAt_id.sub (continuousAt_const (y:=(1:ℂ)))).tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (1:ℂ) ({1}ᶜ) ≤ 𝓝 1))
  have hh := tendsto_const_nhds (x := (2:ℂ)⁻¹) |>.mul (riemannZeta_residue_one.add hlin)
  convert hh using 1 <;> first | (ext; dsimp [H]; ring) | norm_num
end PoleTest
```

</details>

<details>
<summary>ZeroPole.lean</summary>

```lean
import PoleTest
open GateA_W5_07_v2 Filter Topology
noncomputable section
namespace ZeroPole

def spike (n : ℕ) : ℂ := if n = 2 then 1 else 0
def a : ℕ → ℂ := PoleTest.oneSeq - spike
def H (z : ℂ) : ℂ := riemannZeta z - (2 : ℂ)^(-z)
def J (z : ℂ) : ℂ := if 2 < z.re then H z else 1
theorem spikeSum (s : ℂ) : LSeriesHasSum spike s ((2:ℂ)^(-s)) := by
  rw [LSeriesHasSum]
  convert hasSum_ite_eq (2:ℕ) ((2:ℂ)^(-s)) using 1
  ext n
  by_cases h : n = 2
  · subst n
    simp [spike,LSeries.term,Complex.cpow_neg]
  · simp [spike,LSeries.term,h]

def G : ConvergentQuotientChannel 2 1 2 :=
  PoleTest.channel a J (by norm_num [a,PoleTest.oneSeq,spike])
    (by norm_num [a,PoleTest.oneSeq,spike]) (fun s hs => by
      simpa [J,hs,a,H] using (PoleTest.oneSum s (by linarith)).sub (spikeSum s))
theorem near_one : J =ᶠ[𝓝 (1:ℂ)] fun _ => 1 := by
  filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
    (show (1:ℂ) ∈ {z:ℂ | z.re < 2} by change (1:ℂ).re < 2; norm_num)] with z hz
  exact if_neg (not_lt_of_ge (show z.re < 2 from hz).le)

theorem residue : Tendsto (fun z : ℂ => (z-1)*H z) (nhdsWithin 1 ({1}ᶜ)) (𝓝 (1:ℂ)) := by
  have hp : ContinuousAt (fun z : ℂ => (2:ℂ)^(-z)) 1 :=
    (continuousAt_const_cpow (by norm_num : (2:ℂ) ≠ 0)).comp continuousAt_neg
  have hb := (continuousAt_id.sub (continuousAt_const (y := (1:ℂ)))).mul hp
  have hzero : Tendsto (fun z : ℂ => (z-1)*((2:ℂ)^(-z))) (nhdsWithin 1 ({1}ᶜ)) (𝓝 0) := by
    simpa [Pi.mul_def,Pi.sub_def] using (hb.continuousWithinAt (s := ({1}ᶜ))).tendsto
  have hh := riemannZeta_residue_one.sub hzero
  simpa only [H,mul_sub,sub_zero] using hh

def D : QuotientPoleDetectorSpec 2 1 where
  genuine := G
  hgenuine_holo := by
    change DifferentiableAt ℂ (fun z => J z / 1) 1
    simp only [div_one]
    exact (differentiableAt_const (1:ℂ)).congr_of_eventuallyEq near_one
  cancelBound := 0
  hcancel_nonneg := le_rfl
  hgenuine_cancel := by
    change ‖primeWeightedTwistSum 2 (fun n => if n=2 then 1 else 0) (fun _ => 1) a‖ ≤ 0
    norm_num [a,primeWeightedTwistSum,Finset.sum_range_succ,spike,PoleTest.oneSeq]
  hresidue_lower_on_genuine := by
    intro r hr
    have hz : Tendsto (fun z : ℂ => (z-1)*(G.J_fn z/G.R_fn z)) (nhdsWithin 1 ({1}ᶜ)) (𝓝 0) := by
      apply Tendsto.congr' _ (show Tendsto (fun z : ℂ => z-1) _ (𝓝 0) by
        simpa [Pi.sub_def] using ((continuousAt_id.sub (continuousAt_const (y:=(1:ℂ)))).tendsto.mono_left
          (nhdsWithin_le_nhds : nhdsWithin (1:ℂ) ({1}ᶜ) ≤ 𝓝 (1:ℂ))))
      filter_upwards [near_one.filter_mono nhdsWithin_le_nhds] with z h
      simp [G,PoleTest.channel,h]
    rw [tendsto_nhds_unique hr hz,norm_zero,zero_mul]
    exact norm_nonneg _
  hpole_separation := by change 0 < ‖(1:ℂ)‖ * 1; norm_num
  __ := PoleTest.D

theorem zero_bound_hidden_pole :
    D.cancelBound = 0 ∧
    (∀ s : ℂ, 2 < s.re → D.genuine.J_fn s / D.genuine.R_fn s = H s) ∧
    Tendsto (fun z : ℂ => (z-1)*H z) (nhdsWithin 1 ({1}ᶜ)) (𝓝 (1:ℂ)) :=
  ⟨rfl,fun s hs => by simp [D,G,PoleTest.channel,J,hs],residue⟩
end ZeroPole
```

</details>

<details>
<summary>TwistTest.lean</summary>

```lean
import GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2
open GateA_W5_07_v2 Filter Topology
noncomputable section
namespace ChecksConverse
set_option maxHeartbeats 1000000

theorem conductors (Q : ℕ) : ∃ q, Q < q ∧ InShiftedCoprimeFamily q := by
  refine ⟨1 + 3*evenA5RamifiedPrime*(Q+1),?_,by omega,?_⟩
  · unfold evenA5RamifiedPrime; omega
  · exact (Nat.coprime_add_mul_left_left _ _ _).2 (by simp)

def hacked (z : ℂ) : ℂ := if 1 < z.re then 1 else (z-3/4)⁻¹
def cutoff (Q : ℕ) : DegreeThreeTwistSystem where
  CharAt := fun _ => Bool
  hchar_nonempty := fun _ _ => ⟨true⟩
  hprim_multiplicity := fun _ _ _ _ => ⟨false,true,by decide⟩
  L_untwisted := fun _ => 1
  huntwisted_right_holo := differentiableOn_const 1
  huntwisted_euler_norm := tendsto_const_nhds
  L_shiftedTwist := fun q _ z => if q ≤ Q then 1 else hacked z
  hshifted_right_holo := by
    intro q _ _
    apply (differentiableOn_const (1:ℂ)).congr
    intro s hs
    change 1 < s.re at hs
    simp [hacked,hs]
  hshifted_euler_norm := by
    intro q _ _
    apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := (1:ℂ)))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with σ hσ
    simp [hacked,hσ]
  twistedConductor := fun q => shiftedConverseBaseConductor*q^3
  hcond_formula := fun _ _ => rfl

lemma hacked_bad : ¬ DifferentiableOn ℂ hacked {s : ℂ | 1/2 ≤ s.re} := by
  intro h
  let t : ℂ := 3/4
  have ht : t.re = 3/4 := by norm_num [t,Complex.div_re]
  have hmem : {s : ℂ | 1/2 ≤ s.re} ∈ 𝓝 t :=
    Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show t ∈ {s:ℂ | 1/2 < s.re} by change 1/2 < t.re; rw [ht]; norm_num)) (fun z (hz : (1:ℝ)/2 < z.re) => (show (1:ℝ)/2 ≤ z.re from hz.le))
  have hd := (h t (mem_of_mem_nhds hmem)).differentiableAt hmem
  have he : hacked =ᶠ[𝓝 t] (fun z : ℂ => (z-t)⁻¹) := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show t ∈ {s:ℂ | s.re < 1} by change t.re < 1; rw [ht]; norm_num)] with z hz
    exact if_neg (not_lt_of_ge (show z.re < 1 from hz).le)
  have hi := hd.congr_of_eventuallyEq he.symm
  have htr : DifferentiableAt ℂ (fun z : ℂ => z+t) 0 := by fun_prop
  have h' : DifferentiableAt ℂ (fun z : ℂ => (z-t)⁻¹) ((fun z : ℂ => z+t) 0) := by simpa using hi
  exact (differentiableAt_inv_iff.mp (by simpa [Function.comp_def] using h'.comp 0 htr)) rfl

lemma cutoff_sep (Q : ℕ) : SatisfiesFiniteCutoffH5 Q (cutoff Q) ∧ ¬ SatisfiesAbsoluteH5 (cutoff Q) := by
  constructor
  · intro q hq _ _
    simpa only [cutoff,if_pos hq] using (differentiableOn_const (s:={s:ℂ|1/2 ≤ s.re}) (1:ℂ))
  · intro ha
    obtain ⟨q,hq,hf⟩ := conductors Q
    exact hacked_bad (by simpa only [cutoff,if_neg (not_le.mpr hq)] using ha q hf true)

theorem arbitrary_functions : ∃ f₃ fR fJ : ℂ → ℂ,
    Differentiable ℂ f₃ ∧ Differentiable ℂ fR ∧ Differentiable ℂ fJ ∧
    ∀ s : ℂ, 1 < s.re → fJ s = fR s * f₃ s :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 1, differentiable_const _, differentiable_const _, differentiable_const _, by simp⟩
elab "frozenPacket" : term => return Lean.mkConst ((Lean.Name.num `_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2 0) ++ `GateA_W5_07_v2.modelPacketDecomp)
theorem fake_prime13 : ∃ D : PacketDecomp, D.frobClass 13 = A5FrobClass.c5B :=
  ⟨frozenPacket, rfl⟩
theorem normalized_flip {F : Type} [Field F] [NumberField F] (C : GRHFreeF12ReciprocityCert F)
    (Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    SpectrumFlipSeparatesPair C.p C.q Q (1 : ClassGroup (NumberField.RingOfIntegers F) →* ℂˣ)
      (fun n => if n=C.q then (1-Polynomial.X)^12 else (1+Polynomial.X)^12) := by
  simp [SpectrumFlipSeparatesPair,C.hpq_ne,Polynomial.coeff_zero_eq_eval_zero]
  all_goals compute_degree!

theorem converse : Target_W5_07_ConverseAndTwinBoundary := by
  refine ⟨?_,conductors,fun Q => ⟨cutoff Q,cutoff_sep Q⟩,?_,?_,?_,?_⟩
  · rintro ⟨C,_,_,g,_,_,G,_,_,c,hc⟩ ⟨C',_,_,t,_,_,T,_,_,d,hd⟩ hs
    change C = C' at hs
    subst C'
    intro hrel
    constructor
    · intro hg q hq χ
      obtain ⟨U,hU,_,he⟩ := hrel q hq χ
      exact (hU.mul (hg q hq χ)).congr (fun s hs => he s hs)
    · intro ht q hq χ
      obtain ⟨U,hU,hne,he⟩ := hrel q hq χ
      apply ((ht q hq χ).div hU hne).congr
      intro s hs
      change G q χ s = T q χ s / U s
      apply (eq_div_iff (hne s hs)).mpr
      simpa [mul_comm] using (he s hs).symm
  · intro s; unfold offCenterFEFactor; ring
  · unfold offCenterFEFactor
    linear_combination (1/10000:ℂ) * Complex.I_sq
  · norm_num [offCenterFEFactor,Complex.ext_iff,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,pow_two]
  · intro h
    have hr : Tendsto (fun x : ℝ => (offCenterFEFactor (x:ℂ)).re) atTop (𝓝 (1:ℝ)) :=
      Complex.continuous_re.continuousAt.tendsto.comp h
    obtain ⟨B,hB⟩ := eventually_atTop.1 (hr.eventually_lt_const (show (1:ℝ)<2 by norm_num))
    let x := max B 4
    have hx : (4:ℝ) ≤ x := le_max_right _ _
    have hv := hB x (le_max_left _ _)
    have e : (offCenterFEFactor (x:ℂ)).re = (x-1/2)^2+(1/100:ℝ)^2 := by
      change (((x:ℂ) - 1 / 2)^2+(1/100:ℂ)^2).re = _
      norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im] <;> ring
    change (offCenterFEFactor (x:ℂ)).re < 2 at hv
    rw [e] at hv
    nlinarith [sq_nonneg (x-4)]
theorem archiveBridgeFree : Target_W5_07_ArchiveERHAndArtinBridge := by
  refine ⟨?_,?_,?_,stub_satisfier_check.2.1,stub_satisfier_check.2.2.1⟩
  · intro hh L _ _
    obtain ⟨Z,hd,he,hz⟩ := hh L
    exact ⟨Z,hd,he,fun s hp hne hzero => hne (hz s hp hzero)⟩
  · intro z a b c d k ha hz hab hacd hd; omega
  · intros; exact arbitrary_functions
theorem class_core_iff : Target_W5_07_GRHFreeF12Reciprocity ↔
    ∀ (F : Type) [Field F] [NumberField F] (C : GRHFreeF12ReciprocityCert F),
    ∃ P Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      Ideal.absNorm P.asIdeal = C.p ∧ Ideal.absNorm Q.asIdeal = C.q ∧ primeIdealClass P = primeIdealClass Q := by
  constructor
  · intro h F _ _ C
    obtain ⟨P,Q,hP,hQ,e,_,_⟩ := h F C
    exact ⟨P,Q,hP,hQ,e⟩
  · intro h F _ _ C
    obtain ⟨P,Q,hP,hQ,e⟩ := h F C
    exact ⟨P,Q,hP,hQ,e,fun ψ => congrArg ψ e,fun ψ E hf => by rw [e]; exact hf.2.2.2.2.2⟩
end ChecksConverse

```

</details>

<details>
<summary>DiscTest.lean</summary>

```lean
import GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2
open GateA_W5_08_v2 Set Metric
noncomputable section
namespace DiscTest
abbrev V := Fin 2 → ℂ
def unitBall : Set V := ball 0 1
lemma log_lb (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    r ≤ Real.log ((1+r)/(1-r)) := by
  have ha : 0 < 1+r := by linarith
  have hb : 0 < 1-r := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos ha hb))
  rw [inv_div]
  apply (le_sub_comm).mpr
  rw [div_le_iff₀ ha]
  nlinarith [mul_nonneg h0 hb.le]
lemma length_bounds {L : ℝ} {p q : V} (h : HolomorphicDiscChain unitBall L p q) :
    dist p q ≤ 2 * L := by
  induction h with
  | refl _ => simp
  | step f a hf hm ha _ ih =>
    have h0 : 0 ∈ ball (0:ℂ) 1 := by simp
    have hb : MapsTo f (ball 0 1) (closedBall (f 0) 2) := by
      intro z hz
      have h1 : dist (f z) 0 < 1 := hm z hz
      have h2 : dist (f 0) 0 < 1 := hm 0 h0
      rw [mem_closedBall]
      linarith [dist_triangle_right (f z) (f 0) 0]
    have hstep := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hb
      (show a ∈ ball (0:ℂ) 1 by simpa using ha)
    simp only [div_one, dist_zero_right] at hstep
    exact (dist_triangle _ (f 0) _).trans (by linarith [dist_comm (f 0) (f a),log_lb ‖a‖ (norm_nonneg _) ha])
lemma positive (p q : V) (hpq : p ≠ q) : 0 < kobayashiDiscPseudodist unitBall p q := by
  classical
  unfold kobayashiDiscPseudodist
  rw [if_neg hpq]
  split_ifs with hc
  · apply lt_of_lt_of_le (show (0:ℝ) < dist p q/2 by exact half_pos (dist_pos.mpr hpq))
    apply le_csInf hc
    intro L hL
    linarith [length_bounds hL]
  · norm_num
lemma atBall (x : V) (hx : x ∈ unitBall) :
    ∃ γ : ℂ → V, DifferentiableOn ℂ γ (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, γ z ∈ unitBall) ∧ γ 0 = x ∧ ∃ a ∈ ball (0:ℂ) 1, γ a ≠ x := by
  have hx1 : ‖x‖ < 1 := by simpa [unitBall] using hx
  let R : ℝ := (1-‖x‖)/2
  have hR : 0 < R := by dsimp [R]; linarith
  refine ⟨fun z => x + (z*(R:ℂ)) • (1 : V), by fun_prop, ?_, by simp, 1/2, by norm_num, ?_⟩
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have hh := norm_add_le x ((z*(R:ℂ)) • (1:V))
    rw [norm_smul, norm_one, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le] at hh
    simp only [unitBall, mem_ball, dist_zero_right]
    dsimp [R] at *
    nlinarith [mul_lt_mul_of_pos_right hz1 hR]
  · intro he
    have he0 := congrFun he (0:Fin 2)
    change x 0 + ((1 / 2 : ℂ) * (R:ℂ)) * 1 = x 0 at he0
    have hz : (R:ℂ) = 0 := by linear_combination 2*he0
    exact hR.ne' (Complex.ofReal_eq_zero.mp hz)
def ballModel (L : NonAffineK3ADELatticeSpec) : NonAffineK3ADEComplexModel 2 :=
  ⟨by decide, L, unitBall, ⟨0, by simp [unitBall]⟩, atBall⟩
lemma no_coverage (L : NonAffineK3ADELatticeSpec) :
    ¬ IntrinsicSmoothLocusZeroDist (ballModel L).U := by
  intro hc
  obtain ⟨y,_,_,hne,hy⟩ := hc.2.2.2 0 (by simp [ballModel,unitBall])
  exact (positive 0 y hne).ne' hy
lemma relabel (M : NonAffineK3ADEComplexModel 2) (L : NonAffineK3ADELatticeSpec) :
    ∃ M' : NonAffineK3ADEComplexModel 2, M'.U = M.U ∧ M'.lattice = L :=
  ⟨{M with lattice := L}, rfl, rfl⟩
def flatModel (L : NonAffineK3ADELatticeSpec) : NonAffineK3ADEComplexModel 2 where
  hN_ge_two := by decide
  lattice := L
  U := univ
  hU_nonempty := univ_nonempty
  hlocal_holo_curve x _ := by
    refine ⟨fun z => x + z • (1 : V), by fun_prop, fun _ _ => mem_univ _, by simp, 1/2, by norm_num, ?_⟩
    intro he
    have e := congrFun he (0:Fin 2)
    change x 0 + (1/2 : ℂ)*1 = x 0 at e
    exact (by norm_num : (1/2:ℂ)*1 ≠ 0) ((add_eq_left).mp e)
lemma covered (L : NonAffineK3ADELatticeSpec) : IntrinsicSmoothLocusZeroDist (flatModel L).U := by
  refine ⟨univ_nonempty, kobayashiDiscPseudodist_self _, kobayashiDiscPseudodist_nonneg _, ?_⟩
  intro x _
  let g : ℂ → V := fun z => x+z • (1:V)
  have h := kobayashiDiscPseudodist_eq_zero_of_entireCurve (U:=Set.univ) g (by dsimp [g]; fun_prop)
    (fun _ => mem_univ _) 1
  refine ⟨x+1,mem_univ _,mem_univ _,?_,by simpa [g,flatModel] using h⟩
  intro he
  have e := congrFun he (0:Fin 2)
  change x 0 = x 0+1 at e
  exact (one_ne_zero : (1:ℂ) ≠ 0) (add_eq_left.mp e.symm)
lemma coneObstruction : Target_W5_08_ArchiveConeEntireCurveObstruction := by
  rintro M r s θ E B h g hg hm ⟨w,hw,ho⟩
  exact not_archiveHyperbolicModulo_of_nonradial_entireCurve g hg hm w hw ho
end DiscTest
```

</details>

<details>
<summary>GeomCore.lean</summary>

```lean
import DiscTest
open GateA_W5_08_v2 Set
noncomputable section
namespace GeomCore
lemma oddK3 : ∃ L : NonAffineK3ADELatticeSpec, L.isEnriquesQuotient = false ∧
    latticePairing L.nsMatrix L.H L.H = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;0,-2]
  let H : Fin 2 → ℤ := ![1,0]
  let v : Fin 2 → ℤ := ![0,1]
  refine ⟨{ρ:=2,hρ_ge_two:=by decide,hρ_le_twenty:=by decide,isEnriquesQuotient:=false,
           nsMatrix:=M,hns_symm:=by decide,H:=H,hH_big:=by decide,hhodge_index:=?_,
           k:=1,hk_pos:=by decide,adeRoots:=fun _ => v,hade_self_neg_two:=fun _ => by decide,
           hade_offdiag_nonneg:=fun a b h => (h (Subsingleton.elim _ _)).elim,
           hH_contracts_ade:=fun _ => by decide,hade_neg_def:=?_},rfl, (show latticePairing M H H = 1 by decide)⟩
  · intro w hw he
    have hz : w 0 = 0 := by simpa [M,H,latticePairing,Fin.sum_univ_two] using he
    have hn : w 1 ≠ 0 := fun e => hw (by funext i; fin_cases i <;> assumption)
    simp [M,latticePairing,Fin.sum_univ_two,hz]
    nlinarith [sq_pos_of_ne_zero hn]
  · intro w hw
    have hn : w 0 ≠ 0 := fun e => hw (by funext i; fin_cases i; exact e)
    simp [M,v,latticePairing,Fin.sum_univ_two,Fin.sum_univ_one]
    nlinarith [sq_pos_of_ne_zero hn]
lemma only_counts : Target_W5_08_LeakFreeZeroDistAndKummerCount ↔
    Set.ncard {D : Finset (Fin 4 → ZMod 2) | IsKummerGoodOrbifoldDeletion D} = 307 ∧
    Set.ncard {D : Finset (Fin 4 → ZMod 2) | IsKummerBadOrbifoldDeletion D} = 65228 := by
  refine ⟨fun h => h.2.2,fun h => ⟨?_,⟨stub_satisfier_check.1,stub_satisfier_check.2.1⟩,h⟩⟩
  intro X _ U d G hU hd hn hs hG
  refine ⟨hU,hd,hn,?_⟩
  intro x hx
  obtain ⟨S,hsub,hS,hK,hxS,hcont,hexit⟩ := hs x hx
  obtain ⟨y,hy,hm⟩ := hK.exists_isMinOn hS hcont
  refine ⟨y,hx,hsub hy,(fun e => hxS (e ▸ hy)),le_antisymm ?_ (hn x y)⟩
  by_contra! hpos
  exact hG (hexit ⟨d x y,hpos,fun z hz => hm hz⟩)
lemma nonempty_cone_fixture : BombieriLangHeights.Arithmetic.Brody.cone (M:=1) (0:ℂ)
    (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => 1) = puncturedC2 := by
  ext y
  simp [BombieriLangHeights.Arithmetic.Brody.cone,BombieriLangHeights.Arithmetic.Brody.value,puncturedC2]

theorem good_full_bad_split (D : Finset (Fin 4 → ZMod 2)) :
    IsKummerGoodOrbifoldDeletion Finset.univ ∧ ¬ IsKummerGoodOrbifoldDeletion ∅ ∧
    (D.Nonempty ↔ IsKummerGoodOrbifoldDeletion D ∨ IsKummerBadOrbifoldDeletion D) := by
  classical
  refine ⟨⟨Finset.univ_nonempty,by simp⟩,fun h => Finset.not_nonempty_empty h.1,?_⟩
  constructor
  · intro hd
    exact (em (IsKummerGoodOrbifoldDeletion D)).imp_right (fun hn => ⟨hd,hn⟩)
  · exact fun h => h.elim And.left And.left

theorem r8_plane (h : MordellPlaneCurves.Statement) : EffectiveMordell.Arithmetic.CurveHeights.Plane := by
  intro d δ K _ _ i G H hd hδ hG hH P hev j
  have he : ![P 0,P 1] = P := by funext k; fin_cases k <;> rfl
  have hb := h δ K i G H hδ hG hH (P 0) (P 1) (by simpa only [he] using hev)
  rw [hd] at hb
  fin_cases j
  · exact le_trans (le_max_left _ _) hb
  · exact le_trans (le_max_right _ _) hb

theorem r8_residual : Target_W5_08_FullArrow_R8 ↔
    (MordellPlaneCurves.Statement → Target_W5_08_UnconditionalPlaneGenus) :=
  ⟨fun h p => (h p).2,fun h p => ⟨r8_plane p,h p⟩⟩

theorem genus_zero_control : ¬ EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight 0 ∧
    ¬ EffectiveMordell.HasModel 0 := by
  constructor <;> intro h <;> exact h.1.ne_zero rfl

theorem r9_extraction_probe (h : UniformBombieriLang.Statement) :
    UniformBombieriLang.UniformPoints.PointBounds.Count := by
  fail_if_success have exactTarget : UniformMordellCount.Statement := h.2.2
  exact h.2.2

theorem r9_forces_finite (a : Target_W5_08_FullArrow_R9) (h : UniformBombieriLang.Statement)
    (F : Type) [Field F] [NumberField F] (C : UniformMordellCount.Arithmetic.SmoothCurve F)
    (hg : 2 ≤ C.genus) : Finite C.Point := by
  have hb := a h F C hg
  exact ENat.card_lt_top.mp (hb.trans_lt (ENat.natCast_lt_top _))

theorem genus_reducible_controls (G : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) (hr : ¬ Irreducible G) :
    ¬ EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight G ∧ ¬ EffectiveMordell.HasModel G :=
  ⟨fun h => hr h.1, fun h => hr h.1⟩
end GeomCore
```

</details>

<details>
<summary>HelperTest.lean</summary>

```lean
import Wave14_Front1_Diophantine_Formal
open Wave14Front1 Polynomial
noncomputable section
namespace HelperTest
theorem zero_divides_versus_floor (f : Polynomial ℚ) (α : ℝ) :
    f^2 ∣ (0 : Polynomial ℚ) ∧ (X-C α)^2 ∣ (0 : Polynomial ℚ).map (algebraMap ℚ ℝ) ∧
    ¬ 3*2 ≤ (0 : Polynomial ℚ).natDegree := by simp
theorem weak_existential {f : Polynomial ℚ} {α : ℝ} (hi : Irreducible f) (hd : f.natDegree=3)
    (hr : Polynomial.aeval α f = 0) : ∃ (N : Polynomial ℚ) (h : ℕ),
      N ≠ 0 ∧ (X-C α)^h ∣ N.map (algebraMap ℚ ℝ) ∧ f^h ∣ N ∧ 3*h = N.natDegree := by
  exact ⟨1,0,by simp⟩
theorem ratio_sharp (c b : ℕ) :
    (24*(7*c+2*b)=7*(24*c+7*b) ↔ b=0) ∧
    (3*(7*c+2*b)<24*c+7*b ↔ 0<c ∨ 0<b) := by omega
theorem rational_distinct_example :
    1/((2:ℝ)*3) = |1/2-1/3| ∧
    |(2:ℝ)/5-1/2| ≤ 2*(2:ℝ)^(-3:ℝ) ∧ |(2:ℝ)/5-1/3| ≤ 2*(3:ℝ)^(-3:ℝ) := by norm_num
theorem negative_kappa_fails :
    |(0:ℝ)-0/1| ≤ (1/9)*(1:ℝ)^(-(-1):ℝ) ∧
    |(0:ℝ)-1/3| ≤ (1/9)*(3:ℝ)^(-(-1):ℝ) ∧
    (0:ℝ)/1 ≠ 1/3 ∧ ¬ 1 ≤ 2*(1/9:ℝ)*(1:ℝ)^(1-(-1):ℝ)*3 := by norm_num
theorem positive_C_forced {x y γ C a b : ℝ} (hx : |γ-x| ≤ C*a) (hy : |γ-y| ≤ C*b)
    (ha : 0 < a) (hb : 0 < b) (hne : x ≠ y) : 0 < C := by
  by_contra! h
  have hx0 := le_antisymm (hx.trans (mul_nonpos_of_nonpos_of_nonneg h ha.le)) (abs_nonneg _)
  have hy0 := le_antisymm (hy.trans (mul_nonpos_of_nonpos_of_nonneg h hb.le)) (abs_nonneg _)
  exact hne ((sub_eq_zero.mp (abs_eq_zero.mp hx0)).symm.trans (sub_eq_zero.mp (abs_eq_zero.mp hy0)))
theorem gap_nonneg
    (γ : ℝ) (p₁ p₂ : ℤ) (q₁ q₂ : ℕ) (C κ : ℝ)
    (hq₁ : 1 ≤ q₁)
    (hκ : 0 ≤ κ)
    (hdistinct : (p₁ : ℝ) / (q₁ : ℝ) ≠
      (p₂ : ℝ) / (q₂ : ℝ))
    (happrox₁ : |γ - (p₁ : ℝ) / (q₁ : ℝ)| ≤
      C * (q₁ : ℝ) ^ (-κ))
    (happrox₂ : |γ - (p₂ : ℝ) / (q₂ : ℝ)| ≤
      C * (q₂ : ℝ) ^ (-κ))
    (hqorder : q₁ ≤ q₂) :
    1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤
        |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| ∧
    1 ≤ 2 * C * (q₁ : ℝ) ^ (1 - κ) * (q₂ : ℝ) := by
  have hq₂ := hq₁.trans hqorder
  have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hCnon : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans happrox₁) (Real.rpow_pos_of_pos hq₁pos _)
  have hq₂pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂
  have hqorderR : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hqorder
  let z : ℤ := p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ)
  have hz : z ≠ 0 := by
    intro hzero
    apply hdistinct
    apply (div_eq_div_iff hq₁pos.ne' hq₂pos.ne').2
    have hcross : p₁ * (q₂ : ℤ) = p₂ * (q₁ : ℤ) := by
      exact sub_eq_zero.mp hzero
    exact_mod_cast hcross
  have hzabsZ : (1 : ℤ) ≤ |z| := by
    by_cases hznonneg : 0 ≤ z
    · rw [abs_of_nonneg hznonneg]
      omega
    · have hzneg : z < 0 := lt_of_not_ge hznonneg
      rw [abs_of_neg hzneg]
      omega
  have hzabsR : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast hzabsZ
  have hfrac :
      (p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ) =
        (z : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    dsimp [z]
    push_cast
    field_simp [hq₁pos.ne', hq₂pos.ne']
    <;> ring
  have hprodpos : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) :=
    mul_pos hq₁pos hq₂pos
  have hgap :
      1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤
        |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| := by
    rw [hfrac, abs_div, abs_of_pos hprodpos]
    exact div_le_div_of_nonneg_right hzabsR hprodpos.le

  have hpow : (q₂ : ℝ) ^ (-κ) ≤ (q₁ : ℝ) ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos hq₁pos hqorderR (by linarith)
  have htri :
      |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| ≤
        |γ - (p₁ : ℝ) / (q₁ : ℝ)| +
          |γ - (p₂ : ℝ) / (q₂ : ℝ)| := by
    calc
      |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| =
          |(((p₁ : ℝ) / (q₁ : ℝ)) - γ) +
            (γ - ((p₂ : ℝ) / (q₂ : ℝ)))| := by congr 1; ring
      _ ≤ |((p₁ : ℝ) / (q₁ : ℝ)) - γ| +
          |γ - ((p₂ : ℝ) / (q₂ : ℝ))| := abs_add_le _ _
      _ = |γ - (p₁ : ℝ) / (q₁ : ℝ)| +
          |γ - (p₂ : ℝ) / (q₂ : ℝ)| := by
            rw [abs_sub_comm ((p₁ : ℝ) / (q₁ : ℝ)) γ]
  have hupper :
      |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| ≤
        2 * C * (q₁ : ℝ) ^ (-κ) := by
    calc
      |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| ≤
          |γ - (p₁ : ℝ) / (q₁ : ℝ)| +
            |γ - (p₂ : ℝ) / (q₂ : ℝ)| := htri
      _ ≤ C * (q₁ : ℝ) ^ (-κ) + C * (q₂ : ℝ) ^ (-κ) :=
        add_le_add happrox₁ happrox₂
      _ ≤ C * (q₁ : ℝ) ^ (-κ) + C * (q₁ : ℝ) ^ (-κ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hCnon)
      _ = 2 * C * (q₁ : ℝ) ^ (-κ) := by ring

  have hcombined :
      1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤
        2 * C * (q₁ : ℝ) ^ (-κ) := hgap.trans hupper
  have hscaled :
      1 ≤ (2 * C * (q₁ : ℝ) ^ (-κ)) *
        ((q₁ : ℝ) * (q₂ : ℝ)) := by
    calc
      1 = (1 / ((q₁ : ℝ) * (q₂ : ℝ))) *
          ((q₁ : ℝ) * (q₂ : ℝ)) := by field_simp [hprodpos.ne']
      _ ≤ (2 * C * (q₁ : ℝ) ^ (-κ)) *
          ((q₁ : ℝ) * (q₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right hcombined hprodpos.le
  have hshift :
      (q₁ : ℝ) ^ (1 - κ) =
        (q₁ : ℝ) * (q₁ : ℝ) ^ (-κ) := by
    calc
      (q₁ : ℝ) ^ (1 - κ) =
          (q₁ : ℝ) ^ ((1 : ℝ) + (-κ)) := by congr 1 <;> ring
      _ = (q₁ : ℝ) ^ (1 : ℝ) * (q₁ : ℝ) ^ (-κ) := by
        first
        | rw [Real.rpow_add (by positivity)]
        | rw [Real.rpow_add]
      _ = (q₁ : ℝ) * (q₁ : ℝ) ^ (-κ) := by simp
  refine ⟨hgap, ?_⟩
  calc
    1 ≤ (2 * C * (q₁ : ℝ) ^ (-κ)) *
        ((q₁ : ℝ) * (q₂ : ℝ)) := hscaled
    _ = 2 * C * (q₁ : ℝ) ^ (1 - κ) * (q₂ : ℝ) := by
      rw [hshift]
      ring


end HelperTest
```

</details>

<details>
<summary>BoundaryTest.lean</summary>

```lean
import GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2
import GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2
noncomputable section
namespace BoundaryTest
open GateA_W5_05_v2 GateA_W5_07_v2
theorem conductor_two : InShiftedCoprimeFamily 2 ∧
    ¬ ∃ χ : DirichletCharacter ℂ 2, χ.IsPrimitive := by
  refine ⟨by unfold InShiftedCoprimeFamily evenA5RamifiedPrime; decide,?_⟩
  rintro ⟨χ,h⟩
  have eq : χ = 1 := by
    apply MulChar.ext
    intro x
    have hx : x = (1 : (ZMod 2)ˣ) := (show ∀ w : (ZMod 2)ˣ, w=1 by decide) x
    subst x
    simp
  rw [eq,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at h
  omega
theorem unchanged_point_cover_bound {A target rF rK dK eK cOut : ℝ} {m : ℕ}
    (hA : 0 < A) (hm : 2 ≤ m)
    (hr : 0 ≤ rF) (he : 0 ≤ eK)
    (floor : rF ≤ rK+dK)
    (transfer : (m:ℝ)*(A*rK + A*dK + eK) ≤ target*rF + cOut) :
    (2*A-target)*rF ≤ cOut := by
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hbase : 0 ≤ A*(rK+dK) := mul_nonneg hA.le (hr.trans floor)
  have h1 := mul_le_mul_of_nonneg_right hmR hbase
  have h2 := mul_le_mul_of_nonneg_left floor hA.le
  nlinarith [mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) he]
end BoundaryTest
```

</details>

<details>
<summary>Precision.lean</summary>

```lean
import ForgeSystem
import PoleTest
import GeomCore
open GateA_W5_05_v2 GateA_W5_07_v2 GateA_W5_08_v2 Filter Topology Polynomial
noncomputable section
namespace Precision

theorem diagonal_difference :
    MvPolynomial.aeval (fun _ : Fin 4 => (X : Polynomial ℤ)) CForge.P = 0 ∧
    MvPolynomial.aeval (fun _ : Fin 2 => (X : Polynomial ℤ)) thuePurePadePoly = 2-X^3 := by
  constructor
  · simp [CForge.P]
  · simp [thuePurePadePoly]
    ring

theorem reduced_aux_scale (p : ℤ) (q : ℕ) (hq : 0 < q) (k : ℤ) (hk : k ≠ 0) :
    let x := (p : ℚ) / q
    let u := x + (k:ℚ)⁻¹
    k.natAbs^2 ≤ q^2 * (u.den * (u.den * (u.den * 1))) := by
  let x := (p : ℚ) / q
  let u := x + (k:ℚ)⁻¹
  have h0 : (x.den : ℤ) ∣ (q:ℤ) := by
    simpa [x,Rat.divInt_eq_div] using Rat.den_dvd p (q:ℤ)
  have hq' : x.den ∣ q := by exact_mod_cast h0
  have h : u-x = (k:ℚ)⁻¹ := by dsimp [u]; ring
  have hd : k.natAbs ∣ u.den*x.den := by
    simpa [h,Rat.den_inv,hk] using Rat.sub_den_dvd u x
  have hkdiv : k.natAbs ∣ q*u.den := hd.trans (by rw [mul_comm q]; exact Nat.mul_dvd_mul_left _ hq')
  have hle := Nat.le_of_dvd (Nat.mul_pos hq u.pos) hkdiv
  change k.natAbs^2 ≤ q^2 * (u.den * (u.den * (u.den * 1)))
  calc
    k.natAbs^2 ≤ (q*u.den)^2 := Nat.pow_le_pow_left hle 2
    _ ≤ (q*u.den)^2*u.den := Nat.le_mul_of_pos_right _ u.pos
    _ = _ := by ring

theorem small_true_residue_passes_comparison {r : ℂ}
    (hr : Tendsto (fun z : ℂ => (z-1)*PoleTest.H z) (nhdsWithin 1 ({1}ᶜ)) (𝓝 r)) :
    ‖r‖ * PoleTest.D.kernelSensitivity ≤
    ‖primeWeightedTwistSum 2 PoleTest.D.w PoleTest.D.η PoleTest.D.genuine.a_quot‖ := by
  have he := tendsto_nhds_unique hr PoleTest.hidden_pole.2.1
  rw [he]
  norm_num [PoleTest.D,PoleTest.G,PoleTest.channel,primeWeightedTwistSum,Finset.sum_range_succ,
    PoleTest.mixed,PoleTest.oneSeq,LSeries.delta,norm_inv]
  change 1 / 2 ≤ ‖PoleTest.mixed 2‖
  norm_num [PoleTest.mixed,PoleTest.oneSeq,LSeries.delta,norm_inv]

abbrev Place := IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)
def term (P : GenuineEulerPacket) (v : Place) (s : ℂ) : ℂ :=
  ((P.localPoly (Ideal.absNorm v.asIdeal)).eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹
def Represents (P : GenuineEulerPacket) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v : Place => term P v s) (f s)

theorem actual_product (D : PacketDecomp) (hp : ∀ v : Place, Nat.Prime (Ideal.absNorm v.asIdeal))
    (c r j : ℂ → ℂ) (hc : Represents D.chi3 c) (hr : Represents D.R_pkt r)
    (hj : Represents D.J_pkt j) (s : ℂ) (hs : 1 < s.re) : j s = r s * c s := by
  apply (hj.2 s hs).unique
  have hh := (hr.2 s hs).mul (hc.2 s hs)
  have e : (fun v : Place => term D.R_pkt v s * term D.chi3 v s) =
      (fun v : Place => term D.J_pkt v s) := by
    funext v
    simp only [term,D.hbrauer_J_eq_R_chi3 _ (hp v),Polynomial.eval_mul,mul_inv_rev]
    exact mul_comm _ _
  rwa [← e]

theorem singleton_exit {X : Type} [TopologicalSpace X] {U : Set X} {d : X → X → ℝ}
    (h : SmoothLocusZeroDist U d) : ∀ x ∈ U,
    ∃ S : Set X, S ⊆ U ∧ S.Nonempty ∧ IsCompact S ∧ x ∉ S ∧ ContinuousOn (d x) S ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, δ ≤ d x y) → False) := by
  intro x hx
  obtain ⟨y,_,hy,hne,hz⟩ := h.2.2.2 x hx
  refine ⟨{y},Set.singleton_subset_iff.mpr hy,Set.singleton_nonempty _,isCompact_singleton,?_,
    continuousOn_singleton _ _,?_⟩
  · simpa using hne
  · rintro ⟨δ,hδ,hb⟩
    have hv := hb y (Set.mem_singleton _)
    linarith

end Precision
```

</details>

<details>
<summary>HodgeAndGerms.lean</summary>

```lean
import GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2
import GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2
open GateA_W5_08_v2 Filter Topology
noncomputable section
namespace HodgeAndGerms

def ratPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, v i * (M i j : ℚ) * w j

lemma castPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) :
    (latticePairing M v w : ℚ) = ratPair M (fun i => (v i : ℚ)) (fun i => (w i : ℚ)) := by
  simp [latticePairing,ratPair]

lemma scalePair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℚ) (a b : ℚ) :
    ratPair M (fun i => a*v i) (fun j => b*w j) = (a*b)*ratPair M v w := by
  simp only [ratPair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rationalHodge (L : NonAffineK3ADELatticeSpec) (v : Fin L.ρ → ℚ) (hne : v ≠ 0)
    (hperp : ratPair L.nsMatrix (fun i => (L.H i : ℚ)) v = 0) :
    ratPair L.nsMatrix v v < 0 := by
  let D : ℕ := ∏ i, (v i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (v i).pos)
  have hp : (0 : ℚ) < D := by exact_mod_cast hD
  have hd (i : Fin L.ρ) : (v i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose a ha using hd
  let w (i : Fin L.ρ) : ℤ := (v i).num * (a i : ℤ)
  have hw (i : Fin L.ρ) : (w i : ℚ) = (D : ℚ)*v i := by
    have hnum := (div_eq_iff (show ((v i).den:ℚ) ≠ 0 by exact_mod_cast (v i).pos.ne')).mp
      (Rat.num_div_den (v i))
    dsimp [w]
    rw [ha i]
    push_cast
    rw [hnum]
    ring
  have hwne : w ≠ 0 := by
    intro h
    apply hne
    funext i
    have hz : w i = 0 := congrFun h i
    have hz' : (D:ℚ) * v i = 0 := by rw [← hw i,hz]; simp
    exact (mul_eq_zero.mp hz').resolve_left hp.ne'
  have hfun := funext hw
  have hg : (latticePairing L.nsMatrix L.H w : ℚ) = 0 := by
    rw [castPair,hfun]
    have h := scalePair L.nsMatrix (fun i => (L.H i : ℚ)) v 1 (D:ℚ)
    simpa only [one_mul,hperp,mul_zero] using h
  have hneg := L.hhodge_index w hwne (by exact_mod_cast hg)
  have hneg' : ratPair L.nsMatrix (fun i => (w i:ℚ)) (fun i => (w i:ℚ)) < 0 := by
    rw [←castPair]; exact_mod_cast hneg
  rw [hfun,scalePair] at hneg'
  by_contra! hv
  exact (not_lt_of_ge (mul_nonneg (mul_nonneg hp.le hp.le) hv)) hneg'

theorem common_zero_rejected (R : ℂ → ℂ) (z : ℂ) (hz : R z = 0)
    (hn : ∀ᶠ w in nhdsWithin z ({z}ᶜ), R w ≠ 0) :
    ¬ ContinuousAt (fun w => R w / R w) z := by
  intro hc
  have ho : Tendsto (fun w => R w / R w) (nhdsWithin z ({z}ᶜ)) (𝓝 (1:ℂ)) :=
    Tendsto.congr' (hn.mono (fun w hw => (div_self hw).symm)) tendsto_const_nhds
  have h0 : Tendsto (fun w => R w / R w) (nhdsWithin z ({z}ᶜ)) (𝓝 (0:ℂ)) := by
    simpa [hz] using (hc.continuousWithinAt (s := ({z}ᶜ))).tendsto
  exact zero_ne_one (tendsto_nhds_unique h0 ho)

end HodgeAndGerms
```

</details>

<details>
<summary>AuditProbes.lean</summary>

```lean
import BoundaryTest
import ForgePoly
import ForgeRound
import ForgeSystem
import Core05
import TwistTest
import PoleTest
import DiscTest
import GeomCore
import HelperTest
open Lean Elab Command
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def candidates : Array Name := #[`BoundaryTest, `ForgePoly, `ForgeRound, `ForgeSystem, `Core05, `TwistTest, `PoleTest, `DiscTest, `GeomCore, `HelperTest]
def archives : Array Name := #[`AbcInequalityRelative, `EffectiveMordellSharp, `EffectiveRoth, `ArtinHolomorphy, `ExtendedRiemannHypothesis, `MordellPlaneCurves, `EffectiveMordell, `UniformBombieriLang, `UniformMordellCount, `BombieriLangHeights]
theorem indirectAuditControl : EffectiveRoth.Statement := EffectiveRoth.statement

def endpointHits (env : Environment) (start : Name) (localModules forbidden : NameSet) :
    NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut hits : NameSet := {}
  let mut pending := #[start]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden.contains n then hits := hits.insert n
    if n != start then
      let some i := env.getModuleIdxFor? n | continue
      if !localModules.contains env.header.moduleNames[i.toNat]! then continue
    let some c := env.checked.get.find? n | panic! "missing checked constant"
    for dep in c.getUsedConstantsAsSet do
      pending := pending.push dep
  return hits

run_cmd do
  let env ← getEnv
  let localModules := NameSet.ofList (candidates ++ #[`GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2, `GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2, `GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2, `Wave14_Front1_Diophantine_Formal] ++ archives).toList
  let endpoints := NameSet.ofList (archives.toList.map (· ++ `statement))
  for m in candidates do
    let some i := env.getModuleIdx? m | throwError "missing module {m}"
    for n in env.header.moduleData[i.toNat]!.constNames do
      let some c := env.checked.get.find? n | throwError "missing constant {n}"
      let hits := endpointHits env n localModules endpoints
      unless hits.isEmpty do throwError "{n} reaches endpoints {hits.toList}"
      let axs ← Lean.collectAxioms n
      let bad := axs.filter (fun ax => !(#[`propext, `Classical.choice, `Quot.sound] : Array Name).contains ax)
      unless bad.isEmpty do throwError "{n} has forbidden axioms {bad}"
      let k := if c.isTheorem then "THM" else "OTHER"
      logInfo m!"DECL|{m}|{n}|{privateToUserName n}|{k}"
      elabCommand (← `(#print axioms $(mkCIdent n)))
  for m in archives do
    let n := m ++ `statement
    let axs ← Lean.collectAxioms n
    unless axs.contains `sorryAx do throwError "positive control missed {n}"
    logInfo m!"CONTROL|{n}"
    elabCommand (← `(#print axioms $(mkCIdent n)))
  let hits := endpointHits env `indirectAuditControl localModules endpoints
  unless hits.toList == [`EffectiveRoth.statement] do throwError "ineffective traversal {hits.toList}"
  logInfo m!"PATHCONTROL|{hits.toList}"
#print axioms indirectAuditControl
```

</details>

<details>
<summary>AuditDelta.lean</summary>

```lean
import Precision
import ZeroPole
import HodgeAndGerms

open Lean Elab Command
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def candidates : Array Name := #[`Precision, `ZeroPole, `HodgeAndGerms]
def archives : Array Name := #[`AbcInequalityRelative, `EffectiveMordellSharp, `EffectiveRoth, `ArtinHolomorphy, `ExtendedRiemannHypothesis, `MordellPlaneCurves, `EffectiveMordell, `UniformBombieriLang, `UniformMordellCount, `BombieriLangHeights]
theorem indirectAuditControl : EffectiveRoth.Statement := EffectiveRoth.statement

def endpointHits (env : Environment) (start : Name) (localModules forbidden : NameSet) :
    NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut hits : NameSet := {}
  let mut pending := #[start]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden.contains n then hits := hits.insert n
    if n != start then
      let some i := env.getModuleIdxFor? n | continue
      if !localModules.contains env.header.moduleNames[i.toNat]! then continue
    let some c := env.checked.get.find? n | panic! "missing checked constant"
    for dep in c.getUsedConstantsAsSet do
      pending := pending.push dep
  return hits

run_cmd do
  let env ← getEnv
  let localModules := NameSet.ofList (candidates ++ #[`BoundaryTest, `ForgePoly, `ForgeRound, `ForgeSystem, `Core05, `TwistTest, `PoleTest, `DiscTest, `GeomCore, `HelperTest, `GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2, `GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2, `GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2, `Wave14_Front1_Diophantine_Formal] ++ archives).toList
  let endpoints := NameSet.ofList (archives.toList.map (· ++ `statement))
  for m in candidates do
    let some i := env.getModuleIdx? m | throwError "missing module {m}"
    for n in env.header.moduleData[i.toNat]!.constNames do
      let some c := env.checked.get.find? n | throwError "missing constant {n}"
      let hits := endpointHits env n localModules endpoints
      unless hits.isEmpty do throwError "{n} reaches endpoints {hits.toList}"
      let axs ← Lean.collectAxioms n
      let bad := axs.filter (fun ax => !(#[`propext, `Classical.choice, `Quot.sound] : Array Name).contains ax)
      unless bad.isEmpty do throwError "{n} has forbidden axioms {bad}"
      let k := if c.isTheorem then "THM" else "OTHER"
      logInfo m!"DECL|{m}|{n}|{privateToUserName n}|{k}"
      elabCommand (← `(#print axioms $(mkCIdent n)))
  for m in archives do
    let n := m ++ `statement
    let axs ← Lean.collectAxioms n
    unless axs.contains `sorryAx do throwError "positive control missed {n}"
    logInfo m!"CONTROL|{n}"
    elabCommand (← `(#print axioms $(mkCIdent n)))
  let hits := endpointHits env `indirectAuditControl localModules endpoints
  unless hits.toList == [`EffectiveRoth.statement] do throwError "ineffective traversal {hits.toList}"
  logInfo m!"PATHCONTROL|{hits.toList}"
#print axioms indirectAuditControl
```

</details>

The independent finite computations below used exact polynomial factorization and four-bit XOR addition. Their results are separate from the Lean kernel census.

<details>
<summary>Reproduce the prime-13 test and all Kummer deletion counts</summary>

```python
from collections import Counter
from itertools import combinations
from sympy import Poly, symbols

x = symbols("x")
f = Poly(x**5 - x**4 - 18*x**3 - 15*x**2 + 13*x + 3, x, modulus=13)
assert f.discriminant() % 13 != 0
assert sorted((q.degree(), e) for q, e in f.factor_list()[1]) == [(1, 1), (1, 1), (3, 1)]

good = Counter()
for deleted in range(1, 1 << 16):
    kept = [v for v in range(16) if not (deleted >> v & 1)]
    if all(not (deleted >> (a ^ b ^ c) & 1) for a, b, c in combinations(kept, 3)):
        good[len(kept)] += 1
assert good == {0: 1, 1: 16, 2: 120, 4: 140, 8: 30}
assert sum(good.values()) == 307
assert 65535 - sum(good.values()) == 65228
```

</details>

## Wiki validation

Exactly one entry was submitted through `python3 wiki/tools/submit_inbox.py`, with receipt `20261210-040606_spec-review_wave5-v2-and-c2r_364c.md`. Its sources use repository-relative links. The entry was reread after publication and passed the frontmatter, link and privacy checks. The requested command `uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited **0**. It reported nine attack checks, the arithmetic framework and the B13 SymPy certificate passed, with 19 pages, 41 Lean inventory rows and zero broken internal links. The final source hashes matched the pinned table.
