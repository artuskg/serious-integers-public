# W4L-c3r Gate B and Wave 5 Gate A

**Decision at `9109f339569a444cd430f21bc9a928a734df5fee`. Hold all three Wave 5 dispatches.** Each frozen module compiled unchanged and passed kernel replay. The formal failures concern what a successful submission could claim. The strongest counterexamples are a single rational orbit accepted as a multi-orbit system, a detector that accepts a genuine simple pole at zero cancellation cost, and a “geometric model” whose lattice can be held fixed while zero-distance coverage changes. [Cross-family review and promotion criteria](../../tools/spec_integrity_checklist.md#L21-L39)

| W4L-c3r | Verdict | Decisive evidence |
|---|---|---|
| A · B55 | **PASS** | A positive denominator exists exactly when every modulus is positive. The divisibility equivalence includes zero moduli and the empty family. |
| B · B60 | **QUALIFY** | The fixed-vector floor holds. For the Jordan block the exact strict-expansion condition is `a ≠ 0 ∨ b > 0`, independently of `c`. The submitted determinant hypothesis is redundant. |
| C · W4-08 | **PASS** for the quotient and sign witness. **QUALIFY** for the negative controls. | The quotient has the predicted dimension and the two generators act by minus identity. Several coefficient checks test only arithmetic in a one-dimensional vector space. |

| Frozen Gate A | Dispatch verdict | What needs to change |
|---|---|---|
| W5-05 | **PATCH-BEFORE-DISPATCH** | Require independently certified multiscale orbits and effective constants, and derive the cover's target height estimate from its arithmetic data. |
| W5-07 | **PATCH-BEFORE-DISPATCH** | Bind all weight support, coefficients, analytic functions, residues, packets and twist characters to the intended arithmetic system. |
| W5-08 | **PATCH-BEFORE-DISPATCH** | Bind the lattice and distance to a realized surface. Give the geometric obstruction and the archive height implication their own checked signatures. |

## Kernel evidence

[computed] Lean 4.34.1 identified itself as `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib was `d13f23b723b8a846827a245b89c10fc7d3f11612`. All 8,908 official package objects matched the pinned build manifest, including 8,530 Mathlib objects. Each of the four review sources and each of the ten direct archive imports matched its pinned Git blob. Rebuilding the ten archive objects from these bytes reproduced the shared objects byte for byte. The frozen compiles used those unmodified objects. All three stub digests matched Carbon's published register. [Frozen manifest](gate_a_stubs/GATE_A_CONTRACTS.md#L13-L24)

| Source | Lines | Public / private theorems | Stored declarations | Compile errors / warnings | Replay exit | SHA-256 of source |
|---|---:|---:|---:|---:|---:|---|
| [Wave14_Front2_Front3_Algebraic_Formal.lean](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean) | 1031 | 39 / 0 | 111 | 0 / 14 | 0 | `6bb0b505af979fce9238d86b6fe47ebaeadb08763c78f4dfe964257f60303bb6` |
| [GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean) | 624 | 6 / 1 | 192 | 0 / 0 | 0 | `c539ea3ff22eb91807b7ba82c3834535972998c8f99f978d184a2c8a80ad768f` |
| [GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean) | 491 | 5 / 5 | 194 | 0 / 0 | 0 | `dd7560d30068de58f91015026c3ffdcd143dea743398d3687cb662819f237ba3` |
| [GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean) | 425 | 4 / 0 | 105 | 0 / 0 | 0 | `d02844afe42ffd29b228e9ce035c422da59ed9373005d694e7db749265d3182e` |

[computed] An imported-environment driver enumerated every declaration recorded by the kernel for the four modules. It issued `#print axioms` on each actual kernel name, including mangled private names, and traversed constants occurring in types and bodies through all four modules and their archive imports. The ten archived endpoints were the forbidden destinations. All **602** stored declarations had only allowlisted axioms and zero paths to those endpoints. All **60** named source theorems used precisely `propext`, `Classical.choice` and `Quot.sound`. The 39 c3r theorems are all public. The stubs add 15 public and 6 private theorems. Carbon's published 6/5/4 counts are public-only. Every one of the 12 target proposition definitions also passed the declaration scan. *Public-name extraction in the toolkit* *(private archive)* · [Frozen c3r source audit](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L989-L1031)

[computed] Positive controls reported `sorryAx` for **10/10** imported lowercase `.statement` theorems. A separate driver-only theorem using `EffectiveRoth.statement` triggered both the dependency-path detector and the axiom detector. The clean uppercase `.Statement` types are legitimate hypothesis types. There were 14 c3r linter messages at lines 48, 52, 58, 222, 625, 632, 764, 765 and 950. Repeated messages account for the difference between line and warning counts. All three stubs had zero warnings. [Example of unused proof alternatives](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L618-L634) · [Target definitions versus theorem bodies](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L350-L388)

## Gate B results

**A · B55.** The formula for `d e₀` is `lcm(u) ∣ d` for every natural `d`. Scratch proved the converse to the positivity assertion for every family, since any positive multiple of all the moduli forces each modulus to be positive. The empty family has LCM 1. With `[4,6]`, 12 works and 6 fails, distinguishing the LCM from the product 24. The shipped `[2,3,5]` cannot distinguish those formulas. With `[0]`, every positive candidate fails. Dropping `d > 0` from least-positive minimality admits 0 even for `[2]`. The doubled-central-vector control changes the specified idempotent and tests its normalization. The full growing-rank Hecke construction requires additional input beyond this denominator identity. [Order and main theorems](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L37-L106) · [Positive and negative fixtures](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L108-L181) · [Scope of B55](../../wiki/pages/10-verified-building-blocks.md#L389-L393)

**B · B60.** For a fixed vector with positive quadratic energy, cancellation gives `1 ≤ α²`, and `0 ≤ α` gives `1 ≤ α`. The shipped semidefinite control genuinely invalidates the floor at `α=0`. Scratch also tested the discarded sign at `α=−1`, the zero linear map on a positive vector without fixedness, and the identity at `α=0` without the energy inequality. For a general symmetric form and `w=(x,y)`, the increase under the shear is `2axy + (a+2b)y²`. When `a ≠ 0`, taking `y=1, x=(1−a−2b)/(2a)` makes it 1. At `a=0` the sign is exactly that of `2by²`. Thus the semidefinite example `a=b=0,c=1` is a genuine failure, but singles out only one part of the failure set `a=0, b≤0`. The submitted strict expansion holds on its entire stated positive-definite domain. [Fixed-vector and strict statements](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L186-L226) · [Separate controls for the two conclusions](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L258-L332)

**C · W4-08.** The two invariant-space relations and coset descent work for arbitrary groups. The index and dimension identities use a finite group and allow every pair of subgroups. In the submitted non-normal transposition pair the indices are 3, 3, 6 and 1. The invariant sum has rank 5 inside a space of rank 6. The alternating functional kills the sum, takes value 1 on the identity delta, and descends to an actual linear equivalence of the quotient with ℂ. Scratch constructed the quotient representation for arbitrary subgroups by descending left translation, and proved both transpositions act as minus identity **on every quotient class**. This verifies the sign identification. The kernel result concerns the finite-group module. An arithmetic L-function conclusion would require its own bridge. [Invariants and descent](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L336-L401) · [Dimension and index identities](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L431-L479) · [Non-normal witness](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L509-L515) · [Detector](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L771-L778) · [Quotient coordinate](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L889-L907)

[computed] The join term is essential in a more precise sense than the submitted top/top example. Scratch proved `index(H∩J) < index(H)+index(J) ↔ H ≤ J ∨ J ≤ H` in every finite group. For incomparable subgroups both relative indices over the intersection are at least 2. For nested subgroups the quotient rank is zero. The two distinct transposition subgroups give equality 6 = 3 + 3 after dropping the join in the **inequality**, although dropping the join term from the **dimension identity** breaks that equality. Controls doubling ranks detect numerical perturbations. In particular the last control `e z = 1 ∧ e z ≠ 2 * e z` is witnessed by `e.symm 1` for *every* linear equivalence to ℂ, including a line with trivial action. In contrast, the original detector on the translated identity delta explicitly refutes trivial action. The dispatch permits coefficient mutations for unconditional identities. [Join deletion and rank mutations](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L645-L698) · [Dimension versus inequality](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L714-L746) · [Last sign control](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L969-L987) · [Dispatch instructions](../wave-04L/web_ui_prompts/prompt_w4L_c3r_56pro_front23_algebraic_formal_lean.md#L55-L57)

## W5-05 · PATCH-BEFORE-DISPATCH

| Locked target | Adversarial result |
|---|---|
| `Target_W5_05_SingleOrbitAndArchiveRoth` | **Proved in scratch.** The degree inequality follows from the degree of a nonzero multiple of the mapped cubic and the degree bounds on each cleared monomial. The archived Roth hypothesis specializes with degree 3 and coefficient sum 3 for the plastic cubic. The predicate calls its parameters a rational map but also accepts a zero denominator. In one variable take `P=X₀, r=1, d=3, h=1, num=f, den=0` over ℚ. The cleared polynomial is exactly the nonzero cubic. The inequality still holds. [Clearing and divisibility](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L75-L91) · [Locked conjunction](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L352-L367) · [Archive hypothesis](../../statements_only/statements_only/EffectiveRoth.lean#L15-L28) |
| `Target_W5_05_PlasticCubicBreakthrough` | **Equivalent to bare gain existence at the plastic root.** Scratch proved the cubic-root premise has a real witness, using Selmer irreducibility and a root between 1 and 2. It proved both implications of the equivalence below. [The gain](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L54-L71) · [Plastic target](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L369-L374) |
| `Target_W5_05_PureCubicBreakthrough` | **Same equivalence at the pure cubic root.** The real-root premise is inhabited. A rational cube equal to 2 would give `3 v₂(b)=1`. From an explicit hypothesis `EffectiveRoth.Statement`, scratch built both locked systems with exponent 9/4 using the same rational orbit. This conditional proof uses zero archive proof endpoints. [System and soundness](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L145-L172) · [Pure target](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L376-L378) |
| `Target_W5_05_CoverConservationAndSlopeGap` | **Equivalent to `RadicalDiscriminantConservation`.** Scratch proved the full `ExactFixedToSlopeOneGap` for every real input and extracted the symmetric-envelope obstruction from the stub's existing falsifier. The cross-field radical–discriminant inequality is the remaining mathematical obligation. [Cross-field floor and separate zero-cover statement](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L250-L264) · [Gap](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L335-L348) · [Target](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L380-L388) · [Existing obstruction](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L534-L541) |

**The cubic construction.** Given any `HonestIrrationalityGain γ μ₀` and the cubic-root premise, use `P=X₀−X₁`, `m=2`, contact order 1 and coordinates `p/q,(p+q)/q` at every tested scale. They are distinct points on the one rational parametrization `t ↦ (t,t+1)`. The absolute evaluation is 1. Set `denomScale=1`, `R_rem=0`, `A_lead=1/|γ−p/q|`, and the dummy exponent ratio to `2/1`. Replace the input constant by `min(1,c/2)`. The original lower bound supplies the entire scale budget. The stub supplies the reverse implication through `toHonestGain`. The construction preserves the actual strict irrationality bound while erasing the proposed method. With unrestricted real constants and a `Nonempty` result, the signatures demand no extractable constant or algorithm for the denominator threshold. The single-datum example at `γ=0` is also a different test from a system at an actual cubic root. [Datum and scale budget](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L101-L165) · [Fields used for soundness](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L187-L205) · [Reverse implication](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L231-L241) · [Shipped satisfier](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L416-L426)

**The cover construction.** Scratch inhabited `CoverSavingEnvelopeDatum` with `m=5/2, A_src=4, B_src=−2, A_tgt=2, B_tgt=−5, radF=1, discF=0, radK=0, discK=1, hBase=hLift=1, err=3`. It meets every inequality. This real envelope permits fractional degree, signed slopes and zero lifted radical. The number-field mechanism does require a nontrivial extension, but places no lifting relation between `x` and `y` and contains the desired `AllFieldsAt` outright in `impliesTargetAt`. Its projection uses no `coverWitness`. The gap proves failure of uniform domination over all positive **real** radicals. Its last two implications specialize explicit bounds that have already been assumed. Neither a slope improvement on actual arithmetic points nor the zero-cover Siegel implication is demanded by the locked cover target. [Envelope fields](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L274-L300) · [Arithmetic mechanism and gap](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L307-L348) · [Explicit archive families](../../statements_only/statements_only/AbcInequalityRelative.lean#L43-L57)

**Patch.** Tie the auxiliary choices, contact and leading-term estimates to independently constructed scales. Exclude common low-degree rational parametrizations in the intended sense and require nonzero denominators for rational maps. Specify computable bounds or concrete constants if effectivity is the goal. For a cover improvement, link the lifted point and height to the base point, supply the source inequality as input, and derive its conclusion. Give the admissible obstruction alternative a named target. The dispatch command currently checks only the two mandatory core labels. [Accepted cubic outputs and command](gate_a_stubs/GATE_A_CONTRACTS.md#L94-L125)

## W5-07 · PATCH-BEFORE-DISPATCH

| Locked target | Adversarial result |
|---|---|
| `Target_W5_07_GRHFreeF12Reciprocity` | **Substantive ideal-theoretic core.** Scratch proved that the whole target is equivalent to the existence of two prime ideals of the stated absolute norms in the same ideal class. Character equality follows by congruence. The spectrum conclusion rewrites the class and applies the second half of its premise. The norm ratio excludes `|N(α)|=1`. The signature quantifies over any degree-12 field and any certificate without requiring construction of a benchmark certificate or identifying designated primes among those above a rational prime. [Certificate and flip](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L172-L214) · [Whole target](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L261-L279) |
| `Target_W5_07_ConverseAndTwinBoundary` | **Proved in scratch.** Multiplication and division by the nonvanishing differentiable unit transfer differentiability in both directions. Conductors `1 + 3·41959·(Q+1)` are coprime and exceed any cutoff. The explicit polynomial has the stated symmetry and zero, and its real part grows along the positive real axis. The target never compares finite-cutoff and absolute H5 on a system, never uses the untwisted function, and leaves the primitive-character index arbitrary. Its comment also mentions the separate value at 2. [Twist structures and polynomial](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L218-L257) · [Locked conclusion](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L281-L297) |
| `Target_W5_07_ArchiveERHAndArtinBridge` | **Proved in scratch.** The ERH conjunct contraposes the zero-location clause. The integer inequalities give the sharp lower bound `4k`, attained at `(z,a,b,c,d)=(0,−k,k,k,0)`. Positive even `k` gives at least 8. For the Artin conjunct the backing premise supplies irreducibility, nontriviality and precisely the Euler factors required by the archive. The proof constructs no even-A₅ packet or pole detector. [Backing predicate](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L157-L167) · [Exact bridge](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L308-L330) · [ERH archive](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L14) · [Artin archive](../../statements_only/statements_only/ArtinHolomorphy.lean#L40-L51) |

**Prime support and detection.** Let `B=4`, put `w(2)=1, w(4)=T` and use zero elsewhere. Scratch proved admissibility for every real `T`. The prime normalization ignores 4 but the actual twist sum includes it. With `T=−1` and all twists and coefficients equal to 1, the sum vanishes. Even genuine prime-only support leaves a second hole. At `B=2,s₀=1` take the weight concentrated at 2, `R(s)=1`, `a_R=a_quot=δ₁`, and define `a_J` by the required convolution. For **any** function `J`, the same data satisfy `kernelSensitivity=1, cancelBound=0`. With `J(s)=(s−1)⁻¹` the quotient has a simple pole. Scratch proved its punctured residue identity `(s−1)(J/R)=1` and failure of differentiability at 1. The asserted sensitivity/residue separation occurs in the comment but has no field connecting the sum to this residue. The existing zero-weight and zero-denominator checks still work. [Weight, sum and detector](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L57-L101) · [Original weight controls](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L335-L354)

**Packets and twists.** An explicit checked `PacketDecomp` has `Q_pkt=R_pkt` and every polynomial is a power of `1−X` with the required ramified or unramified degree. This is the scalar pattern already implicit in the shipped fixture. It passes both Brauer identities and the degree/non-unit checks. Backing of a packet occurs in a separate conditional target. The flip predicate alone also accepts `E(q)=0` and `E(p)=1` for every class character. For twists, `CharAt(q)=Empty` makes all three H5 predicates hold vacuously. Even with `CharAt(q)=Unit`, all shifted functions may equal 1 and the untwisted function is arbitrary. As a positive discrimination test, scratch built for **each** cutoff a system with inhabited indices that satisfies finite H5 and fails absolute H5, using 1 below the cutoff and a pole at 1 above it. This last separation is true of the abstract interface but was never requested by its locked proposition. [Packet fields and backing](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L111-L167) · [Flip and H5 predicates](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L208-L252) · [Scalar factors](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L367-L375) · [Shipped packet construction](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L436-L475)

**Reciprocity arithmetic.** Write the principal fractional ideal as `(α)=A/B` with coprime integral ideals. Integrality of `qα` and `p/α` gives `B ∣ (q)` and `A ∣ (p)`. Hence their absolute norms are powers of distinct primes. The norm ratio forces `N(A)=p` and `N(B)=q`, so both are degree-one prime ideals and their quotient is principal. This argument works in any number-field degree. Independently, exact SymPy arithmetic confirmed irreducibility of the specified degree-12 polynomial and replayed both monic integral characteristic polynomials for each of the three published witnesses, with signed norms `−2/47`, `−419/2`, `443/2`. This supplies concrete arithmetic evidence. The general ideal-factorization step above is a mathematical proof and was not formalized in this audit. [Degree-12 data](../checks/webui_audit_w4_03_04_carbon_check.py#L96-L165) · [Exact arithmetic check](../checks/webui_audit_w4_03_04_carbon_check.py#L701-L761) · [Three witness inputs](../checks/webui_audit_w4_03_04_carbon_check.py#L936-L945)

**Patch.** Require `w n=0` off primes, or filter the sum itself as appropriate. Relate the Dirichlet coefficients to the actual functions, and state the implication from a genuine principal part to a lower bound on the same observable before comparing it with cancellation. Require representation-backed packets for the benchmark and genuine shifted characters linked to the untwisted system. If the intended claim concerns the three twin-prime witnesses, require them explicitly. The three mandatory signatures presently accept work even if no detector is constructed. [Mandatory reciprocity outputs and optional detector](gate_a_stubs/GATE_A_CONTRACTS.md#L130-L163)

## W5-08 · PATCH-BEFORE-DISPATCH

| Locked target | Adversarial result |
|---|---|
| `Target_W5_08_FullArrow_R8` | **Faithful direct archive target.** Scratch recovered the plane-height conjunct and proved that the full arrow is equivalent to `MordellPlaneCurves.Statement → PlaneGenus`. This is a conditional residual. [R8](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L176-L180) · [Target archive conjuncts](../../statements_only/statements_only/EffectiveMordell.lean#L98-L107) · [Prior height-clause proof](../lean_direct/DirectArrow_Mordell_Fueter.lean#L25-L41) |
| `Target_W5_08_FullArrow_R9` | **Faithful direct archive target.** A Lean guard tested and rejected the direct projection of the source's `Count` conjunct as the target. Source points are coordinate tuples subject to a general-type condition. Target points are scheme sections with an extended-natural cardinal bound depending on genus and field degree. Scratch proved the locked arrow would force actual finiteness for every curve meeting those premises. A comparison of rational points and explicit bounds still needs a proof. [R9](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L182-L186) · [Source count](../../statements_only/statements_only/UniformBombieriLang.lean#L86-L100) · [Target count](../../statements_only/statements_only/UniformMordellCount.lean#L54-L71) |
| `Target_W5_08_UnconditionalPlaneGenus` | **Faithful independent target.** Both sides fail on every reducible polynomial, including zero, by their required irreducibility. Taking these easy cases leaves the universal equivalence at irreducible inputs. R8 alone supplies it only under the plane-curves statement. The valuation/Riemann–Roch condition and the smooth-curve differential genus have different definitions. [Locked type](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L188-L192) · [Valuation genus](../../statements_only/statements_only/EffectiveMordell.lean#L27-L37) · [Differential genus and equivalence](../../statements_only/statements_only/EffectiveMordell.lean#L83-L102) |
| `Target_W5_08_LeakFreeZeroDistAndKummerCount` | **Sphere conclusion follows by logic. Counts independently verified.** Scratch proved the full conjunction equivalent to the two finite counts. In the sphere implication, under failure of `GeneralType`, negativity of universal strict positivity and nonnegativity already give a zero at a distinct point in `U`. Conversely every such partner gives a compact singleton sphere with continuous restriction. The numerical conjunct counts ternary-closed kept sets. [Pair and coverage](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L53-L64) · [Combinatorial classification](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L93-L106) · [Sphere and counts](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L194-L211) |
| `Target_W5_08_LogarithmicSpecialToHyperbolic` | **Different mathematical obligations are conflated in the contract.** The type is exactly the archive's `LogarithmicHeights.Special → LogarithmicHeights.Hyperbolic`. It mentions no surface, lattice, model, deletion or distance. Scratch tested the direct projection of the premise and found a type mismatch. As a separate geometric claim, universal zero-distance coverage for the stub's models is **false**, with the checked countermodel below. The truth of the archive height implication is unresolved here. [Model and E₈ data](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L139-L173) · [Description and actual type](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L213-L219) · [Distinct archive demands](../../statements_only/statements_only/BombieriLangHeights.lean#L354-L376) |

**Distance and realization.** The fixed endpoint membership conditions reject an external partner and the empty smooth locus. The shipped punctured-ℂ² example really uses entire curves. For an arbitrary set, `SmoothLocusZeroDist` only requires a nonempty locus, zero diagonal, nonnegativity, and a distinct zero-distance partner for each point. Even after imposing every pseudometric axiom in `NonAffineK3ADEGeometricModel`, one can reuse the **same** shipped lattice on `X=Bool, U=univ` with two distances. The zero distance satisfies coverage. The discrete 0/1 distance refutes it. There is no relation between this data and contraction of a surface. In a separate checked example the lattice interface accepts the matrix `diag(2,2,−2)`, `H=e₀` and the single root `e₂`, with its Enriques flag set. Its two orthogonal positive directions contradict the Hodge-index signature of a projective surface's Néron–Severi lattice. The shipped rank-two lattice inhabitation verifies matrix and root identities. A geometric realization requires additional data. [Distance and actual curve model](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L60-L85) · [Lattice and model interfaces](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L108-L150) · [Positive fixture](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L289-L325) · [Contract's realization claim](gate_a_stubs/GATE_A_CONTRACTS.md#L79-L85)

**Kummer enumeration.** The universe has 16 points. For a nonempty deletion, an empty kept set is allowed. A nonempty ternary-closed kept set is an affine subspace, since translating by any one of its points gives a subset containing zero that is closed under addition. Exhausting all 65,535 nonempty deletions with four-bit XOR gave the following results. Repeated entries in a triple automatically return an entry of the kept set. Scratch also proved full deletion is good, empty deletion fails the good predicate, and the two predicates partition all nonempty deletions. The counts are exact computational evidence. A Lean proof of the two literal `Set.ncard` equalities and a geometric identification with orbifold covers are separate obligations. [Predicates counted](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L93-L106) · [Cardinality targets](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L201-L211) · [Earlier mathematical classification](../../wiki/pages/10-verified-building-blocks.md#L599-L601)

| Kept size | 0 | 1 | 2 | 4 | 8 | Total good | Total bad |
|---|---:|---:|---:|---:|---:|---:|---:|
| Deletions | 1 | 16 | 120 | 140 | 30 | **307** | **65,228** |

**Patch.** Preserve the exact R8, R9 and PlaneGenus types. State which independently derived geometric hypothesis gives the sphere obstruction, or label the current implication as a logical helper. Link a realized surface, its contraction, smooth locus and intrinsic disc-chain pseudodistance before asserting an ADE or E₈ result. Keep the combinatorial count distinguishable from geometric uniformization. If the unconditional height transfer or a formal obstruction is a dispatch deliverable, give each accepted option its own checked signature. The contract's W5-08 command checks four labels and omits the frontier label at lines 195–200. [Geometry outputs and acceptance command](gate_a_stubs/GATE_A_CONTRACTS.md#L171-L209)

## Scope of the verdict

The frozen W4L module imports Mathlib alone. Its three parts support **[lean-helper]** at the scopes above. The frozen Gate-A files import the archive and contain proved sanity theorems, but their twelve named targets are definitions of propositions. The manifest's `[lean-direct]` tags certify neither a breakthrough nor proof of those targets. The helper currently assigns a formal tag from clean axioms and presence of archive imports. The protocol additionally requires the relevant post-compile mathematical review. [W4L imports and claimed scope](../lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean#L1-L25) · *Toolkit tag* *(private archive)* · [Promotion criteria](../../tools/spec_integrity_checklist.md#L28-L40)

No complete locked target was refuted. The proved contradictions are to stronger advertised interpretations, particularly that every accepted geometry model must exhibit zero distance or that the detector's numeric fields exclude a simple pole. The number-field radical–discriminant conservation law, the full archive geometry arrows, the unconditional genus identification and the archive logarithmic height implication were not proved here. The classifications above give positive proofs, precise residual obligations, or counterexamples for **every** locked target.


## Axiom transcript and replay identifiers

The following transcript lists each named source theorem in source order. Private theorem rows give their kernel names. An entry appears only after matching a source declaration to its own kernel response.

<details>
<summary>Wave14 · 39 named theorems</summary>

Object SHA-256 `95212668ef38ab50e76f5b63260de6596e47b44e825c5144a73092f3db88190e`. The compiler and the module replay both exited 0.

```text
L63 public   'Wave14.starOrder_idempotent_denom_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
L83 public   'Wave14.starOrder_least_denom_eq_lcm' depends on axioms: [propext, Classical.choice, Quot.sound]
L109 public   'Wave14.starOrder_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L128 public   'Wave14.starOrder_counterexample_without_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
L148 public   'Wave14.starOrder_idempotent_denom_iff_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L155 public   'Wave14.starOrder_least_denom_eq_lcm_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L161 public   'Wave14.starOrder_least_denom_eq_lcm_exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
L170 public   'Wave14.starOrder_idempotent_denom_iff_exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
L192 public   'Wave14.fixed_vector_norm_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
L212 public   'Wave14.unipotent_2x2_strict_no_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
L228 public   'Wave14.unipotent_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L258 public   'Wave14.fixed_vector_norm_ge_one_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L273 public   'Wave14.fixed_vector_norm_ge_one_exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
L290 public   'Wave14.unipotent_2x2_strict_no_contraction_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L300 public   'Wave14.unipotent_counterexample_without_posdef' depends on axioms: [propext, Classical.choice, Quot.sound]
L327 public   'Wave14.unipotent_2x2_strict_no_contraction_exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
L369 public   'Wave14.rightInv_inf_eq_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
L390 public   'Wave14.rightInv_sup_le_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
L433 public   'Wave14.rightInv_finrank_eq_index' depends on axioms: [propext, Classical.choice, Quot.sound]
L448 public   'Wave14.compositum_dim_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
L474 public   'Wave14.compositum_index_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
L509 public   'Wave14.compositum_exists_nontrivial_nonnormal_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
L645 public   'Wave14.compositum_counterexample_without_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
L655 public   'Wave14.rightInv_inf_eq_sup_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L669 public   'Wave14.rightInv_inf_eq_sup_exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
L679 public   'Wave14.rightInv_sup_le_inf_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L693 public   'Wave14.rightInv_sup_le_inf_exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
L700 public   'Wave14.rightInv_finrank_eq_index_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L708 public   'Wave14.rightInv_finrank_eq_index_exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
L714 public   'Wave14.compositum_dim_identity_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L728 public   'Wave14.compositum_dim_identity_exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
L737 public   'Wave14.compositum_index_inequality_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L744 public   'Wave14.compositum_index_inequality_exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
L771 public   'Wave14.compositum_sign_detector' depends on axioms: [propext, Classical.choice, Quot.sound]
L858 public   'Wave14.compositum_sign_detector_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L868 public   'Wave14.compositum_sign_detector_exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
L898 public   'Wave14.compositum_sign_quotient_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
L969 public   'Wave14.compositum_sign_quotient_witness_exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L980 public   'Wave14.compositum_sign_quotient_witness_exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

<details>
<summary>GateA_W5_05 · 7 named theorems</summary>

Object SHA-256 `90bd7c40c5769c5e01b1a5a70ecbf75aedf7bb5d2327e21ef3b879d5958304b3`. The compiler and the module replay both exited 0.

```text
L169 public   'GateA_W5_05.multiOrbitCubicSystem_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
L393 public   'GateA_W5_05.auxDiffPoly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
L402 private  '_private.GateA_W5_05_Front1_Cubic_SlopeOne_Spec.0.GateA_W5_05.auxDiffPoly_mem_support' depends on axioms: [propext, Classical.choice, Quot.sound]
L421 public   'GateA_W5_05.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
L534 public   'GateA_W5_05.stub_falsifier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
L609 public   'GateA_W5_05.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L614 public   'GateA_W5_05.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

<details>
<summary>GateA_W5_07 · 10 named theorems</summary>

Object SHA-256 `5ec3eaa54e48240c3692411ca9987f3436588edca1b8d38d2d74f4f1959ab2a5`. The compiler and the module replay both exited 0.

```text
L341 public   'GateA_W5_07.rejects_zero_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
L356 public   'GateA_W5_07.rejects_trivial_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
L371 private  '_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec.0.GateA_W5_07.one_sub_X_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
L375 private  '_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec.0.GateA_W5_07.unramModelPoly_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
L383 private  '_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec.0.GateA_W5_07.one_sub_X_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
L391 private  '_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec.0.GateA_W5_07.unramModelPoly_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
L396 private  '_private.GateA_W5_07_Front3_Artin_Reciprocity_Spec.0.GateA_W5_07.unramModelPoly_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
L436 public   'GateA_W5_07.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
L479 public   'GateA_W5_07.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L484 public   'GateA_W5_07.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

<details>
<summary>GateA_W5_08 · 4 named theorems</summary>

Object SHA-256 `bc33d1fbb51b4464b2285c33956314360f721224a64ddb56f5f39f98b51af527`. The compiler and the module replay both exited 0.

```text
L231 public   'GateA_W5_08.stub_falsifier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
L289 public   'GateA_W5_08.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
L410 public   'GateA_W5_08.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
L416 public   'GateA_W5_08.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

<details>
<summary>Ten positive archive controls</summary>

```text
'AbcInequalityRelative.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'EffectiveMordellSharp.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'EffectiveRoth.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'ArtinHolomorphy.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'ExtendedRiemannHypothesis.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'MordellPlaneCurves.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'EffectiveMordell.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'UniformBombieriLang.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'UniformMordellCount.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'BombieriLangHeights.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

</details>

## Reproducible adversarial proofs

The 13 scratch modules below contain 71 named proofs. Each compiled and passed `leanchecker -v`. The same axiom and endpoint scan covered their 247 stored declarations. All used only allowlisted axioms and none reached an archived proof endpoint. The scratch proofs are audit evidence, including results stronger than the frozen submissions.

For reproduction, put the four frozen modules and the ten unmodified archive modules on the pinned Lean search path. Save each expanded block under its displayed filename in one scratch project. The blocks appear in an order compatible with their imports. Compile with `lean --root=. -o NAME.olean NAME.lean` and replay with `leanchecker -v NAME` using that project on `LEAN_PATH`.

<details>
<summary>ProbeB.lean · 10 named proofs</summary>

SHA-256 `4d4ac5867289c57f2e8b62b2c9847366ba699521201cb1e4f09e57c15cbb1013`.

```lean
import Wave14_Front2_Front3_Algebraic_Formal
open Wave14
namespace ChecksB
theorem positive_denom_exact {k : ℕ} (u : Fin k → ℕ) :
    (∃ d : ℕ, 0 < d ∧ (fun j => (d : ℤ) * e₀ k j) ∈ starOrder u) ↔ ∀ i, 0 < u i := by
  constructor
  · rintro ⟨d, hd, hm⟩ i
    have hi := Finset.lcm_dvd_iff.mp ((starOrder_idempotent_denom_iff u d).mp hm) i (Finset.mem_univ i)
    exact Nat.pos_of_dvd_of_pos hi hd
  · intro hu
    exact ⟨_, (starOrder_least_denom_eq_lcm u hu).1, (starOrder_least_denom_eq_lcm u hu).2.1⟩

theorem star_shared_factors :
    Finset.univ.lcm (![4,6] : Fin 2 → ℕ) = 12 ∧
    (fun j => (12 : ℤ) * e₀ 2 j) ∈ starOrder (![4,6] : Fin 2 → ℕ) ∧
    (fun j => (6 : ℤ) * e₀ 2 j) ∉ starOrder (![4,6] : Fin 2 → ℕ) := by
  refine ⟨by decide, (starOrder_idempotent_denom_iff _ _).2 (by decide), ?_⟩
  intro h
  exact (by decide : ¬ Finset.univ.lcm (![4,6] : Fin 2 → ℕ) ∣ 6) ((starOrder_idempotent_denom_iff _ _).1 h)

theorem empty_star : Finset.univ.lcm (Fin.elim0 : Fin 0 → ℕ) = 1 := by decide

abbrev energy (a b c : ℝ) (w : Fin 2 → ℝ) := dotProduct w ((symmetricMetric a b c).mulVec w)

theorem energy_difference (a b c : ℝ) (w : Fin 2 → ℝ) :
    energy a b c (unipotentJ.mulVec w) - energy a b c w =
    2*a*w 0*w 1 + (a+2*b)*(w 1)^2 := by
  simp [energy, symmetricMetric, unipotentJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem expansion_exact (a b c : ℝ) :
    (∃ w : Fin 2 → ℝ, energy a b c w < energy a b c (unipotentJ.mulVec w)) ↔
      a ≠ 0 ∨ 0 < b := by
  constructor
  · rintro ⟨w,hw⟩
    by_cases ha : a = 0
    · right
      rw [← sub_pos, energy_difference, ha] at hw
      by_contra hb
      have h := mul_nonpos_of_nonpos_of_nonneg (show 2*b ≤ 0 by linarith [le_of_not_gt hb]) (sq_nonneg (w 1))
      linarith
    · exact Or.inl ha
  · intro h
    by_cases ha : a = 0
    · obtain hb := h.resolve_left (not_not_intro ha)
      refine ⟨![0,1], ?_⟩
      rw [← sub_pos, energy_difference, ha]
      simpa using (show 0 < 2 * b by linarith)
    · let x := (1-a-2*b)/(2*a)
      have hx : 2*a*x = 1-a-2*b := by dsimp [x]; field_simp
      refine ⟨![x,1], ?_⟩
      rw [← sub_pos, energy_difference]
      change 0 < 2*a*x*1+(a+2*b)*1^2
      linarith

theorem sign_floor_matters : (0:ℝ) < 1 ∧ (1:ℝ) ≤ (-1)^2*1 ∧ ¬ (1:ℝ) ≤ -1 := by norm_num

theorem strict_invariant_inclusion :
    rightInv s3H ⊔ rightInv s3J < rightInv (s3H ⊓ s3J) := by
  obtain ⟨hle,h5,h6⟩ := rightInv_sup_le_inf_exists_nontrivial_satisfier
  apply lt_of_le_of_ne hle
  intro he
  rw [he, h6] at h5
  omega

theorem join_free_fails_iff {G : Type*} [Group G] [Fintype G] (H J : Subgroup G) :
    (H ⊓ J).index < H.index + J.index ↔ H ≤ J ∨ J ≤ H := by
  constructor
  · intro hb
    by_contra! h
    have bd (K M : Subgroup G) (hne : ¬ K ≤ M) : 2 * K.index ≤ (K ⊓ M).index := by
      have e := Subgroup.relIndex_mul_index (H := K ⊓ M) (K := K) inf_le_left
      have hn : (K ⊓ M).relIndex K ≠ 1 := by
        intro hone
        exact hne ((Subgroup.relIndex_eq_one.mp hone).trans inf_le_right)
      have hp : 0 < (K ⊓ M).relIndex K := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
      rw [← e]
      exact Nat.mul_le_mul_right _ (by omega)
    have hH := bd H J h.1
    have hJ := bd J H h.2
    rw [inf_comm J H] at hJ
    omega
  · rintro (h|h)
    · rw [inf_eq_left.mpr h]
      have : 0 < J.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
      omega
    · rw [inf_eq_right.mpr h]
      have : 0 < H.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
      omega

theorem weak_sign_control_universal {V : Type*} [AddCommGroup V] [Module ℂ V] (e : V ≃ₗ[ℂ] ℂ) :
    ∃ z : V, e z = 1 ∧ e z ≠ 2*e z := by
  refine ⟨e.symm 1,e.apply_symm_apply 1,?_⟩
  rw [e.apply_symm_apply]; norm_num

theorem detector_not_trivial_action :
    s3SignDetector (s3LeftTranslate swap01 s3DeltaOne) ≠ s3SignDetector s3DeltaOne := by
  rw [compositum_sign_detector.2.2.1, compositum_sign_detector.2.1]; norm_num
end ChecksB
```

</details>

<details>
<summary>ProbeQuotient.lean · 3 named proofs</summary>

SHA-256 `c554c2ba3a229a4f250168641138e419fafd49b50595a1cbe9b48266319ea1f6`.

```lean
import Wave14_Front2_Front3_Algebraic_Formal
open Wave14
noncomputable section
namespace ChecksQuot
variable {G : Type*} [Group G] (H J : Subgroup G)

private abbrev relations :=
  (rightInv H ⊔ rightInv J).comap (rightInv (H ⊓ J)).subtype

theorem stable (g : G) :
    relations H J ≤ (relations H J).comap (rightInvTranslate (H ⊓ J) g) := by
  intro f hf
  change (f : G → ℂ) ∈ rightInv H ⊔ rightInv J at hf
  obtain ⟨h, hh, j, hj, he⟩ := Submodule.mem_sup.mp hf
  apply Submodule.mem_sup.mpr
  refine ⟨(rightInvTranslate H g ⟨h,hh⟩).1, (rightInvTranslate H g ⟨h,hh⟩).2,
          (rightInvTranslate J g ⟨j,hj⟩).1, (rightInvTranslate J g ⟨j,hj⟩).2,?_⟩
  funext x
  exact congrFun he (g⁻¹*x)

def act (g : G) : EffectiveQuotient H J →ₗ[ℂ] EffectiveQuotient H J :=
  (relations H J).mapQ (relations H J) (rightInvTranslate (H ⊓ J) g) (stable H J g)

theorem act_mk (g : G) (f : rightInv (H ⊓ J)) :
    act H J g ((relations H J).mkQ f) = (relations H J).mkQ (rightInvTranslate (H ⊓ J) g f) := rfl

def quotientRep : Representation ℂ G (EffectiveQuotient H J) where
  toFun := act H J
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨f,rfl⟩ := (relations H J).mkQ_surjective z
    rw [act_mk]
    change (relations H J).mkQ (rightInvTranslate (H ⊓ J) 1 f) = (relations H J).mkQ f
    congr 1
    apply Subtype.ext
    funext x
    simp [Wave14.rightInvTranslate]
  map_mul' g k := by
    apply LinearMap.ext
    intro z
    obtain ⟨f,rfl⟩ := (relations H J).mkQ_surjective z
    rw [Module.End.mul_apply]
    rw [act_mk,act_mk,act_mk]
    congr 1
    apply Subtype.ext
    funext x
    simp [Wave14.rightInvTranslate,mul_assoc]

theorem generators_on_every_class :
    ∀ q : EffectiveQuotient s3H s3J,
      quotientRep s3H s3J swap01 q = -q ∧ quotientRep s3H s3J swap12 q = -q := by
  obtain ⟨e,_,ha,hb⟩ := compositum_sign_quotient_witness
  intro q
  obtain ⟨f,rfl⟩ := (relations s3H s3J).mkQ_surjective q
  constructor
  · apply e.injective
    rw [map_neg]; exact ha f
  · apply e.injective
    rw [map_neg]; exact hb f
end ChecksQuot
```

</details>

<details>
<summary>ProbeSingle.lean · 9 named proofs</summary>

SHA-256 `223afdd959ee2a0e8f98b900df46330ab4894bd6e7cc9ec0df6de45ade66d3cc`.

```lean
import GateA_W5_05_Front1_Cubic_SlopeOne_Spec
open GateA_W5_05 Polynomial
noncomputable section
namespace Single
set_option maxHeartbeats 1500000

theorem degree_floor {m : ℕ} (f : Polynomial ℤ) (P : MvPolynomial (Fin m) ℤ) (r d : Fin m → ℕ)
    (h : ℕ) (num den : Fin m → Polynomial ℚ) (hf : f.natDegree = 3)
    (hp : IsSingleRationalOrbitPullback f P r d h num den) : 3*h ≤ ∑ i, r i*d i := by
  obtain ⟨ha,hd,hn,hdiv⟩ := hp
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

theorem fake_rational_map (f : Polynomial ℤ) (hf : f.natDegree = 3) :
    IsSingleRationalOrbitPullback f (MvPolynomial.X (0 : Fin 1)) (fun _ => 1) (fun _ => 3) 1
      (fun _ => f.map (Int.castRingHom ℚ)) (fun _ => 0) := by
  have hd : (f.map (Int.castRingHom ℚ)).natDegree = 3 := by rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hne : (f.map (Int.castRingHom ℚ)) ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; omega
  have e : clearedRationalOrbit (MvPolynomial.X (0 : Fin 1)) (fun _ => 1) (fun _ => f.map (Int.castRingHom ℚ)) (fun _ => 0) =
      f.map (Int.castRingHom ℚ) := by simp [clearedRationalOrbit, MvPolynomial.support_X, MvPolynomial.coeff_X]
  refine ⟨?_,fun i => ⟨hd.le,by simp⟩,by rw [e]; exact hne, by rw [e,pow_one]⟩
  intro a ha i
  rw [MvPolynomial.support_X,Finset.mem_singleton] at ha
  subst a
  fin_cases i
  simp
end Single
```

</details>

<details>
<summary>CubicCheat.lean · 5 named proofs</summary>

SHA-256 `b773a0479b0c506a7d356f6ebe530a385381fb0b5ac24fa64549fe29176b2de6`.

```lean
import GateA_W5_05_Front1_Cubic_SlopeOne_Spec
open GateA_W5_05
noncomputable section
namespace CubicCheat
set_option maxHeartbeats 2000000
private theorem diff_support {a : Fin 2 →₀ ℕ}
    (ha : a ∈ (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) ℤ).support) :
    a = Finsupp.single 0 1 ∨ a = Finsupp.single 1 1 := by
  have hne : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) ℤ).coeff a ≠ 0 :=
    MvPolynomial.mem_support_iff.mp ha
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X] at hne
  by_cases h0 : Finsupp.single (0 : Fin 2) 1 = a
  · exact Or.inl h0.symm
  · by_cases h1 : Finsupp.single (1 : Fin 2) 1 = a
    · exact Or.inr h1.symm
    · simp [h0, h1] at hne

private theorem shift_eq {K : Type} [Field K] [CharZero K] (p : ℤ) (q : ℕ) (hq : 0 < q) :
    ((p+(q:ℤ) : ℤ) : K) / (q:K) = (p:K) / (q:K) + 1 := by
  push_cast
  field_simp [show (q:K) ≠ 0 by exact_mod_cast hq.ne']

def datum (γ μ₀ : ℝ) (hbase : 2 < μ₀) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (he : 0 < |γ-(p:ℝ)/(q:ℝ)|) : MultiOrbitCubicDatum 2 γ μ₀ where
  hm_ge_two := by decide
  P := MvPolynomial.X 0 - MvPolynomial.X 1
  hP_ne_zero := auxDiffPoly_ne_zero
  r := fun _ => 1
  hr_pos := fun _ => by decide
  hdeg_le := by
    intro a ha i
    rcases diff_support ha with rfl | rfl <;>
    · rw [Finsupp.single_apply]
      split_ifs <;> decide
  h := 1
  hh_pos := by decide
  hdiag_zero := by simp
  coeffL1Budget := 2
  hcoeff_budget := by
    classical
    let s0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let s1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
    have hs01 : s0 ≠ s1 := by
      intro h
      have hval : s0 0 = s1 0 := congrArg (fun f => f 0) h
      simp [s0, s1] at hval
    have hsub : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) ℤ).support ⊆ ({s0, s1} : Finset (Fin 2 →₀ ℕ)) := by
      intro a ha
      rcases diff_support ha with rfl | rfl <;> simp [s0, s1]
    calc
      ∑ a ∈ (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
          MvPolynomial (Fin 2) ℤ).support,
          |((MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) ℤ).coeff a : ℝ)|
        ≤ ∑ a ∈ ({s0, s1} : Finset (Fin 2 →₀ ℕ)),
            |((MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
              MvPolynomial (Fin 2) ℤ).coeff a : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ = 2 := by
          have h01 : (Finsupp.single (0 : Fin 2) 1) ≠ (Finsupp.single (1 : Fin 2) 1) := hs01
          have h10 : (Finsupp.single (1 : Fin 2) 1) ≠ (Finsupp.single (0 : Fin 2) 1) := hs01.symm
          rw [Finset.sum_pair hs01]
          simp only [s0, s1, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, h01, h10, ↓reduceIte]
          norm_num
  C_arch := 1
  hC_arch_pos := by norm_num
  harch_contact := by
    intro u _
    simp only [map_sub, MvPolynomial.aeval_X, pow_one, one_mul, Fin.sum_univ_two]
    simpa only [sub_sub_sub_cancel_right] using (abs_sub (u 0 - γ) (u 1 - γ))
  pVec := ![p,p+(q:ℤ)]
  qVec := ![q,q]
  hq_pos := by intro i; fin_cases i <;> exact hq
  hdistinct_orbits := by
    refine ⟨0,1,by decide,?_⟩
    change (p:ℚ)/(q:ℚ) ≠ ((p+(q:ℤ):ℤ):ℚ)/(q:ℚ)
    rw [shift_eq p q hq]; linarith
  heval_ne_zero := by
    simp only [map_sub,MvPolynomial.aeval_X,Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [shift_eq p q hq]; ring_nf; norm_num
  denomScale := 1
  hdenom_ge_one := by norm_num
  hdenom_le_prod := by
    have h : (1:ℝ) ≤ q := by exact_mod_cast hq
    simpa [Fin.prod_univ_two] using (one_le_mul_of_one_le_of_one_le h h)
  hinteg_lower := by
    simp only [map_sub,MvPolynomial.aeval_X,Matrix.cons_val_zero, Matrix.cons_val_one,one_mul]
    rw [shift_eq p q hq]; norm_num
  A_lead := |γ-(p:ℝ)/(q:ℝ)|⁻¹
  R_rem := 0
  hA_lead_pos := inv_pos.mpr he
  hR_rem_nonneg := by norm_num
  hrem_small := by norm_num
  heval_decomp := by
    simp only [map_sub,MvPolynomial.aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,pow_one,add_zero]
    rw [shift_eq p q hq]; simp [he.ne']
  denomExp := 2
  archGainExp := 1
  hdenom_pos := by norm_num
  hgain_pos := by norm_num
  hratio_ge_two := by norm_num
  hratio_lt_three := by norm_num
  hratio_lt_base := by simpa using hbase

def fromGain {f : Polynomial ℤ} {γ μ₀ : ℝ} (hcubic : IsIrreducibleCubicRoot f γ)
    (H : HonestIrrationalityGain γ μ₀) : MultiOrbitCubicSystem f γ μ₀ where
  hcubic := hcubic
  q₀ := H.q₀
  hq₀_pos := H.hq₀_pos
  μ := H.μ
  c := min 1 (H.c / 2)
  hc_pos := lt_min (by norm_num) (by linarith [H.hc_pos])
  hc_le_one := min_le_left _ _
  hμ_ge_two := H.hμ_ge_two
  hμ_lt_base := H.hμ_lt_base
  datumAt := by
    intro p q hq _
    have hqpos := H.hq₀_pos.trans hq
    have hpow : 0 < (q:ℝ)^(-H.μ) := Real.rpow_pos_of_pos (by exact_mod_cast hqpos) _
    have hb := H.hmeasure p q hq
    have he : 0 < |γ-(p:ℝ)/(q:ℝ)| := (mul_pos H.hc_pos hpow).trans hb
    refine ⟨2, datum γ μ₀ (H.hμ_ge_two.trans_lt H.hμ_lt_base) p q hqpos he,rfl,rfl,?_,?_⟩
    · simpa [datum] using H.hμ_ge_two
    · change 2 * 1 * |γ-(p:ℝ)/(q:ℝ)|⁻¹ * (min 1 (H.c/2) * (q:ℝ)^(-H.μ))^1 ≤ 1
      have hh := mul_le_mul_of_nonneg_right (min_le_right 1 (H.c / 2)) hpow.le
      rw [mul_one,pow_one]
      calc
        2 * |γ - (p:ℝ)/(q:ℝ)|⁻¹ * (min 1 (H.c/2) * (q:ℝ)^(-H.μ)) =
          (2*(min 1 (H.c/2) * (q:ℝ)^(-H.μ))) / |γ - (p:ℝ)/(q:ℝ)| := by ring
        _ ≤ 1 := (div_le_one he).mpr (by linarith)

theorem system_iff_gain {f : Polynomial ℤ} {γ μ₀ : ℝ} (hf : IsIrreducibleCubicRoot f γ) :
    Nonempty (MultiOrbitCubicSystem f γ μ₀) ↔ Nonempty (HonestIrrationalityGain γ μ₀) :=
  ⟨fun ⟨S⟩ => ⟨S.toHonestGain⟩, fun ⟨H⟩ => ⟨fromGain hf H⟩⟩

theorem plastic_iff : Target_W5_05_PlasticCubicBreakthrough ↔
    ∀ γ, IsIrreducibleCubicRoot plasticCubicPoly γ →
      Nonempty (HonestIrrationalityGain γ bugeaudGyoryPlasticBaselineExp) :=
  forall_congr' fun _ => forall_congr' fun h => system_iff_gain h

theorem pure_iff : Target_W5_05_PureCubicBreakthrough ↔
    ∀ γ, IsIrreducibleCubicRoot pureCubicPoly γ →
      Nonempty (HonestIrrationalityGain γ voutierPureBaselineExp) :=
  forall_congr' fun _ => forall_congr' fun h => system_iff_gain h
end CubicCheat
```

</details>

<details>
<summary>ProbeRothReuse.lean · 2 named proofs</summary>

SHA-256 `aa01402416a9386bc211fb244e290ede22574ee1f435c3fcbfa4562858ff539c`.

```lean
import CubicCheat
import ProbeSingle
open GateA_W5_05
noncomputable section
namespace Reuse

theorem archive_as_gain {f : Polynomial ℤ} {γ μ₀ : ℝ}
    (hr : EffectiveRoth.Statement) (hc : IsIrreducibleCubicRoot f γ)
    (hb : (9:ℝ)/4 < μ₀) : Nonempty (HonestIrrationalityGain γ μ₀) := by
  let T : ℝ := (EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold f.natDegree 3 : ℝ) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|))
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp T)
  have hnpos : 0 < n := by exact_mod_cast (Real.exp_pos T).trans hn
  refine ⟨{μ := 9/4, c := 1, q₀ := n, hc_pos := by norm_num, hq₀_pos := hnpos,
           hμ_ge_two := by norm_num, hμ_lt_base := hb, hmeasure := ?_}⟩
  intro p q hq
  have hscale : T ≤ Real.log (q:ℝ) := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast hnpos.trans_le hq)).2
    exact hn.le.trans (by exact_mod_cast hq)
  have h := hr 3 f (by rw [hc.1]; decide) hc.2.1 γ hc.2.2 p (q:ℤ)
    (by exact_mod_cast hnpos.trans_le hq) (by simpa only [Int.cast_natCast] using hscale)
  norm_num at h ⊢
  exact h

theorem both_from_archive (hr : EffectiveRoth.Statement) :
    Target_W5_05_PlasticCubicBreakthrough ∧ Target_W5_05_PureCubicBreakthrough := by
  constructor
  · intro γ h
    apply (CubicCheat.system_iff_gain h).2
    apply archive_as_gain hr h
    norm_num [bugeaudGyoryPlasticBaselineExp,bugeaudGyoryPlasticC]
  · intro γ h
    apply (CubicCheat.system_iff_gain h).2
    apply archive_as_gain hr h
    norm_num [voutierPureBaselineExp]
end Reuse
```

</details>

<details>
<summary>ProbeGap.lean · 5 named proofs</summary>

SHA-256 `2d311d20ac7d9f5495b1d4609a05f1bf32f6398e60b676841194d5066df7a9e7`.

```lean
import GateA_W5_05_Front1_Cubic_SlopeOne_Spec
open GateA_W5_05
open AbcInequalityRelative.Arithmetic.ConstantSlope
noncomputable section
namespace ChecksGap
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

theorem symmetric_already (D : CoverSavingEnvelopeDatum) (h : D.A_src ≤ D.B_src) :
    ¬ D.B_tgt ≤ D.A_tgt := fun ht => stub_falsifier_check.2.2.2.2.2 ⟨D,h,ht⟩

theorem cover_target_iff : Target_W5_05_CoverConservationAndSlopeGap ↔ RadicalDiscriminantConservation :=
  ⟨fun h => h.2.1,fun h => ⟨exact_gap,h,symmetric_already⟩⟩

theorem projection {A B : ℝ} {t : ℕ} (M : NumberFieldCoverSavingMechanism A B t) :
    AllFieldsAt (1 + 1 / ((t:ℝ)+1)) M.B_out M.C_out M.E_out := M.impliesTargetAt

theorem negative_slope_fractional_degree : ∃ D : CoverSavingEnvelopeDatum,
    D.m = 5/2 ∧ D.B_src = -2 ∧ D.radK = 0 ∧ D.err = 3 := by
  let D : CoverSavingEnvelopeDatum :=
    {m := 5/2, A_src := 4, B_src := -2, A_tgt := 2, B_tgt := -5,
     radF := 1, discF := 0, radK := 0, discK := 1, hBase := 1, hLift := 1, err := 3,
     hm_nontrivial := by norm_num, hradF_pos := by norm_num, hdiscF_nonneg := by norm_num,
     hradK_nonneg := by norm_num, hdiscK_nonneg := by norm_num, hhBase_pos := by norm_num,
     hhLift_pos := by norm_num, herr_nonneg := by norm_num, hA_tgt_gt_one := by norm_num,
     hA_strict_saving := by norm_num, hconservation_floor := by norm_num,
     hheight_scale := by norm_num, hsource_bound := by norm_num, hnet_slope_saving := by norm_num}
  exact ⟨D,rfl,rfl,rfl,rfl⟩
end ChecksGap
```

</details>

<details>
<summary>Probe07.lean · 8 named proofs</summary>

SHA-256 `99be7870796d3b8816bd76e9e8ef84176bd83f6e72906624d1a55d15a5fe0e33`.

```lean
import GateA_W5_07_Front3_Artin_Reciprocity_Spec
open GateA_W5_07 Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Checks07

def dirty (T : ℝ) (n : ℕ) : ℝ := if n = 2 then 1 else if n = 4 then T else 0
theorem composite_mass (T : ℝ) : AdmissiblePrimeWeight 4 (dirty T) ∧ dirty T 4 = T := by
  have hf : (Finset.range 5).filter Nat.Prime = ({2,3} : Finset ℕ) := by decide
  refine ⟨⟨by norm_num [dirty], by norm_num [dirty], ?_, ⟨2,Nat.prime_two,by norm_num [dirty]⟩, ?_⟩, by norm_num [dirty]⟩
  · intro n hn
    simp [dirty, show n ≠ 2 by omega, show n ≠ 4 by omega]
  · rw [hf]; norm_num [dirty]

theorem cancel_on_composite : primeWeightedTwistSum 4 (dirty (-1)) (fun _ => 1) (fun _ => 1) = 0 := by
  norm_num [primeWeightedTwistSum, Finset.sum_range_succ, dirty]

def delta1 (n : ℕ) : ℂ := if n = 1 then 1 else 0

def dummyDetector (J : ℂ → ℂ) : QuotientPoleDetectorSpec 2 1 where
  hs₀_half := by norm_num
  w := fun n => if n = 2 then 1 else 0
  hw_adm := stub_satisfier_check.1
  J_fn := J
  R_fn := fun _ => 1
  hR_punctured_ne := Filter.Eventually.of_forall (fun _ => one_ne_zero)
  a_J := fun n => ∑ d ∈ Nat.divisors n, delta1 d * delta1 (n / d)
  a_R := delta1
  a_quot := delta1
  ha_quot_zero := by norm_num [delta1]
  ha_quot_one := by norm_num [delta1]
  ha_R_one := by norm_num [delta1]
  hconv_J_eq_R_mul_quot := fun _ _ _ => rfl
  kernelSensitivity := 1
  hkernel_pos := by norm_num
  cancelBound := 0
  hcancel_nonneg := by norm_num
  hsum_le := by norm_num [primeWeightedTwistSum, Finset.sum_range_succ, delta1]

theorem blind_at_pole : ∃ D : QuotientPoleDetectorSpec 2 1,
    D.cancelBound = 0 ∧ D.kernelSensitivity = 1 ∧ ∀ s : ℂ, D.J_fn s / D.R_fn s = (s-1)⁻¹ := by
  exact ⟨dummyDetector (fun s => (s-1)⁻¹),rfl,rfl,fun s => div_one _⟩

def emptySys (f : ℂ → ℂ) : DegreeThreeTwistSystem where
  CharAt := fun _ => Empty
  L_untwisted := f
  L_shiftedTwist := fun _ e => nomatch e
  twistedConductor := fun q => shiftedConverseBaseConductor * q^3
  hcond_formula := fun _ _ => rfl

theorem empty_character_cheat (f g : ℂ → ℂ) (Q : ℕ) :
    SatisfiesAbsoluteH5 (emptySys f) ∧ SatisfiesFiniteCutoffH5 Q (emptySys g) ∧
      SatisfiesRelativeH5 (emptySys f) (emptySys g) rfl := by
  refine ⟨?_,?_,?_⟩
  · intro _ _ e; exact Empty.elim e
  · intro _ _ _ e; exact Empty.elim e
  · intro _ _ e; exact Empty.elim e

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
    exact ⟨P,Q,hP,hQ,e,fun ψ => congrArg ψ e,fun ψ E hf => by rw [e]; exact hf.2⟩

theorem cannot_fake_norm_one {F : Type} [Field F] [NumberField F] (C : GRHFreeF12ReciprocityCert F) :
    |Algebra.norm ℚ C.α| ≠ 1 := by
  rw [C.hnorm_abs]
  intro h
  have he := (div_eq_one_iff_eq (by exact_mod_cast C.hq.ne_zero : (C.q:ℚ) ≠ 0)).mp h
  exact C.hpq_ne (by exact_mod_cast he)

theorem archive_bridge : Target_W5_07_ArchiveERHAndArtinBridge := by
  refine ⟨?_, ?_, ?_⟩
  · intro h L _ _
    obtain ⟨Z,hd,he,hz⟩ := h L
    exact ⟨Z,hd,he,fun s hp hne hzero => hne (hz s hp hzero)⟩
  · intro z a b c d k ha hz hab hacd hd
    omega
  · intro h pkt L _ _ _ _ V _ _ _ ρ hn hpack
    rcases hpack with ⟨_, hi, hnt, hloc⟩
    exact (h ℚ L V ρ hn hi hnt).2 (fun v z => Polynomial.eval z (pkt.localPoly (Ideal.absNorm v.asIdeal))) hloc

theorem arithmetic_tight (k : ℕ) : let a := -(k : ℤ); let b := (k:ℤ); let c := (k:ℤ);
    0 ≤ a+b ∧ 0 ≤ a+c+0 ∧ (0+3*a+3*b+4*c+5*0) = 4*k := by dsimp; omega
end Checks07
```

</details>

<details>
<summary>ProbeConverse.lean · 2 named proofs</summary>

SHA-256 `4ac69ec4454aac37c5bcf0f278a6f8468ccc1d3f9ff28dbda6762acd787300e8`.

```lean
import GateA_W5_07_Front3_Artin_Reciprocity_Spec
open GateA_W5_07 Filter Topology
noncomputable section
namespace ChecksConverse
set_option maxHeartbeats 1000000

theorem conductors (Q : ℕ) : ∃ q, Q < q ∧ InShiftedCoprimeFamily q := by
  refine ⟨1 + 3*evenA5RamifiedPrime*(Q+1),?_,by omega,?_⟩
  · unfold evenA5RamifiedPrime; omega
  · exact (Nat.coprime_add_mul_left_left _ _ _).2 (by simp)

theorem converse : Target_W5_07_ConverseAndTwinBoundary := by
  refine ⟨?_,conductors,?_,?_,?_⟩
  · rintro ⟨C,g,G,c,hc⟩ ⟨C',t,T,d,hd⟩ hs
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
end ChecksConverse
```

</details>

<details>
<summary>ProbeModels.lean · 4 named proofs</summary>

SHA-256 `aab28e9df8f04341157132711160002d151ddff96970d91900e19592b54cfcf9`.

```lean
import Probe07
import ProbeConverse
open GateA_W5_07 Checks07 ChecksConverse Set Filter Topology
noncomputable section
namespace ChecksModels
theorem pole_residue : ∀ s : ℂ, s ≠ 1 →
    (s-1) * ((dummyDetector (fun z => (z-1)⁻¹)).J_fn s / (dummyDetector (fun z => (z-1)⁻¹)).R_fn s) = 1 := by
  intro s h
  simp [dummyDetector, sub_ne_zero.mpr h]

theorem pole_at_one : ¬ DifferentiableAt ℂ (fun z : ℂ => (z-1)⁻¹) 1 := by
  intro h
  have ht : DifferentiableAt ℂ (fun z : ℂ => z+1) 0 := by fun_prop
  have h' : DifferentiableAt ℂ (fun z : ℂ => (z-1)⁻¹) ((fun z : ℂ => z+1) 0) := by simpa using h
  have hi : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) 0 := by
    simpa [Function.comp_def] using h'.comp 0 ht
  exact (differentiableAt_inv_iff.mp hi) rfl

def cutoffModel (Q : ℕ) : DegreeThreeTwistSystem where
  CharAt := fun _ => Unit
  L_untwisted := fun z => (z-1)⁻¹
  L_shiftedTwist := fun q _ s => if q ≤ Q then 1 else (s-1)⁻¹
  twistedConductor := fun q => shiftedConverseBaseConductor*q^3
  hcond_formula := fun _ _ => rfl

theorem finite_not_infinite (Q : ℕ) : ∃ D : DegreeThreeTwistSystem,
    (∀ q, Nonempty (D.CharAt q)) ∧ SatisfiesFiniteCutoffH5 Q D ∧ ¬ SatisfiesAbsoluteH5 D := by
  refine ⟨cutoffModel Q,fun _ => ⟨()⟩,?_,?_⟩
  · intro q hq _ _
    simpa only [cutoffModel, if_pos hq] using (differentiableOn_const (s:={s:ℂ | 1/2 ≤ s.re}) (c:=(1:ℂ)) : DifferentiableOn ℂ _ _)
  · intro ha
    obtain ⟨q,hq,hf⟩ := conductors Q
    have ed : DifferentiableOn ℂ (fun s : ℂ => (s-1)⁻¹) {s : ℂ | 1/2 ≤ s.re} := by
      simpa [cutoffModel,not_le.mpr hq] using ha q hf ()
    apply pole_at_one
    apply (ed 1 (by norm_num)).differentiableAt
    have hs : {s : ℂ | 1/2 < s.re} ∈ 𝓝 (1:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact mem_of_superset hs (fun z (hz : (1:ℝ)/2 < z.re) => (show (1:ℝ)/2 ≤ z.re from hz.le))

theorem a_unit_shifted_family_has_no_untwisted_constraint (f : ℂ → ℂ) : ∃ D : DegreeThreeTwistSystem,
    D.L_untwisted = f ∧ (∀ q, Nonempty (D.CharAt q)) ∧ SatisfiesAbsoluteH5 D := by
  let D : DegreeThreeTwistSystem :=
    {CharAt := fun _ => Unit, L_untwisted := f, L_shiftedTwist := fun _ _ _ => 1,
     twistedConductor := fun q => shiftedConverseBaseConductor * q^3, hcond_formula := fun _ _ => rfl}
  exact ⟨D,rfl,fun _ => ⟨()⟩,fun _ _ _ => differentiableOn_const (1:ℂ)⟩
end ChecksModels
```

</details>

<details>
<summary>ProbePacket.lean · 7 named proofs</summary>

SHA-256 `b4896bac79981cfc426ba82d0ec55e598e7e5d47ba9851014788e3479eb75ecd`.

```lean
import GateA_W5_07_Front3_Artin_Reciprocity_Spec
open GateA_W5_07
noncomputable section
namespace ChecksPacket
private def unramModelPoly (d : ℕ) : Polynomial ℂ :=
  (1 - Polynomial.X) ^ d

private theorem one_sub_X_coeff_zero :
    (1 - Polynomial.X : Polynomial ℂ).coeff 0 = 1 := by
  simp

private theorem unramModelPoly_coeff_zero (d : ℕ) :
    (unramModelPoly d).coeff 0 = 1 := by
  unfold unramModelPoly
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Polynomial.mul_coeff_zero, ih, one_sub_X_coeff_zero, one_mul]

private theorem one_sub_X_natDegree :
    (1 - Polynomial.X : Polynomial ℂ).natDegree = 1 := by
  apply le_antisymm
  · refine le_trans (Polynomial.natDegree_sub_le 1 Polynomial.X) ?_
    simp
  · apply Polynomial.le_natDegree_of_ne_zero
    simp [Polynomial.coeff_one]

private theorem unramModelPoly_natDegree (d : ℕ) :
    (unramModelPoly d).natDegree = d := by
  unfold unramModelPoly
  rw [Polynomial.natDegree_pow, one_sub_X_natDegree, mul_one]

private theorem unramModelPoly_ne_one {d : ℕ} (hd : 1 ≤ d) :
    unramModelPoly d ≠ 1 := by
  intro h
  have hdeg : (unramModelPoly d).natDegree = (1 : Polynomial ℂ).natDegree :=
    congrArg Polynomial.natDegree h
  rw [unramModelPoly_natDegree, Polynomial.natDegree_one] at hdeg
  omega

/-- Helper builder for a `GenuineEulerPacket` with unramified degree `d_unram ≥ 2` and ramified degree
`d_ram ≤ d_unram` at `evenA5RamifiedPrime`. -/
private def mkModelPacket (d_unram d_ram : ℕ) (hd2 : 2 ≤ d_unram) (hram : d_ram ≤ d_unram) :
    GenuineEulerPacket where
  deg := d_unram
  hdeg_ge_two := hd2
  badPrime := evenA5RamifiedPrime
  localPoly := fun p =>
    if p = evenA5RamifiedPrime then unramModelPoly d_ram else unramModelPoly d_unram
  hconst_one := by
    intro p _hp
    split_ifs <;> exact unramModelPoly_coeff_zero _
  hunram_deg := by
    intro p _hp hne
    simp [hne, unramModelPoly_natDegree]
  hram_deg_le := by
    simp [unramModelPoly_natDegree, hram]
  hinf_nonunit := by
    intro B
    obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes (max B (evenA5RamifiedPrime + 1))
    have hgeB : B ≤ p := le_trans (le_max_left _ _) hpB
    have hgt : evenA5RamifiedPrime + 1 ≤ p := le_trans (le_max_right _ _) hpB
    have hne : p ≠ evenA5RamifiedPrime := by omega
    refine ⟨p, hgeB, hp_prime, ?_⟩
    simp only [hne, ↓reduceIte]
    exact unramModelPoly_ne_one (by omega)

def scalarPacket : PacketDecomp where
  chi3 := mkModelPacket 3 1 (by decide) (by decide)
  P_pkt := mkModelPacket 6 2 (by decide) (by decide)
  Q_pkt := mkModelPacket 12 4 (by decide) (by decide)
  R_pkt := mkModelPacket 12 4 (by decide) (by decide)
  J_pkt := mkModelPacket 15 5 (by decide) (by decide)
  hbad_chi3 := rfl
  hbad_P := rfl
  hbad_Q := rfl
  hbad_R := rfl
  hbad_J := rfl
  hdeg_chi3 := rfl
  hdeg_P := rfl
  hdeg_Q := rfl
  hdeg_R := rfl
  hdeg_J := rfl
  hram_chi3 := by simp [mkModelPacket, unramModelPoly_natDegree]
  hram_P := by simp [mkModelPacket, unramModelPoly_natDegree]
  hram_Q := by simp [mkModelPacket, unramModelPoly_natDegree]
  hram_R := by simp [mkModelPacket, unramModelPoly_natDegree]
  hram_J := by simp [mkModelPacket, unramModelPoly_natDegree]
  hbrauer_J_eq_R_chi3 := by
    intro p _hp
    simp only [mkModelPacket, unramModelPoly]
    split_ifs <;> ring
  hbrauer_J_sq_eq_PQR := by
    intro p _hp
    simp only [mkModelPacket, unramModelPoly]
    split_ifs <;> ring

theorem repeated_scalar_packet : ∃ D : PacketDecomp, D.Q_pkt = D.R_pkt ∧
    (∀ p, D.chi3.localPoly p = (1 - Polynomial.X) ^ (if p = evenA5RamifiedPrime then 1 else 3)) := by
  refine ⟨scalarPacket,rfl,?_⟩
  intro p
  dsimp [scalarPacket,mkModelPacket,unramModelPoly]
  split_ifs <;> rfl

theorem any_spectrum_flip {F : Type} [Field F] [NumberField F] (C : GRHFreeF12ReciprocityCert F)
    (Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (ψ : ClassGroup (NumberField.RingOfIntegers F) →* ℂˣ) :
    SpectrumFlipSeparatesPair C.p C.q Q ψ (fun n => if n = C.q then 0 else 1) := by
  simp [SpectrumFlipSeparatesPair, C.hpq_ne]
end ChecksPacket
```

</details>

<details>
<summary>Probe08.lean · 10 named proofs</summary>

SHA-256 `85225ee22472597de5ffc1ae50eae9c1c9e2050ba80ff129ac69479122241d0c`.

```lean
import GateA_W5_08_Geom_K3ADE_And_R8R9_Spec
open GateA_W5_08 Set
noncomputable section
namespace Checks08

theorem sphere_core {X : Type} (U : Set X) (d : X → X → ℝ) (G : Prop)
    (hn : U.Nonempty) (hr : ∀ x, d x x = 0) (hpos : ∀ x y, 0 ≤ d x y)
    (spheres : ∀ x ∈ U, ∃ S : Set X, S ⊆ U ∧ x ∉ S ∧ ((∀ y ∈ S, 0 < d x y) → G))
    (hg : ¬ G) : SmoothLocusZeroDist U d := by
  classical
  refine ⟨hn,hr,hpos,?_⟩
  intro x hx
  obtain ⟨S,hs,hxS,h⟩ := spheres x hx
  have hex : ¬ ∀ y ∈ S, 0 < d x y := hg ∘ h
  push Not at hex
  obtain ⟨y,hy,hdy⟩ := hex
  exact ⟨y,hx,hs hy,fun e => hxS (e ▸ hy),le_antisymm hdy (hpos x y)⟩

theorem sphere_encoding_iff {X : Type} [TopologicalSpace X] (U : Set X) (d : X → X → ℝ)
    (hn : U.Nonempty) (hr : ∀ x, d x x = 0) (hp : ∀ x y, 0 ≤ d x y) :
    (∀ x ∈ U, ∃ S : Set X, S ⊆ U ∧ S.Nonempty ∧ IsCompact S ∧ x ∉ S ∧
      ContinuousOn (d x) S ∧ ((∀ y ∈ S, 0 < d x y) → False)) ↔ SmoothLocusZeroDist U d := by
  constructor
  · intro s
    apply sphere_core U d False hn hr hp _ id
    intro x hx
    obtain ⟨S,hs,_,_,hnx,_,e⟩ := s x hx
    exact ⟨S,hs,hnx,e⟩
  · intro h x hx
    obtain ⟨y,_,hy,hne,hzero⟩ := h.2.2.2 x hx
    refine ⟨{y},singleton_subset_iff.mpr hy,singleton_nonempty _,isCompact_singleton,?_,continuousOn_singleton _ _,?_⟩
    · simpa using hne
    · intro pos
      have := pos y (mem_singleton _)
      linarith

theorem count_is_only_remaining : Target_W5_08_LeakFreeZeroDistAndKummerCount ↔
    Set.ncard {D : Finset (Fin 4 → ZMod 2) | IsKummerGoodOrbifoldDeletion D} = 307 ∧
    Set.ncard {D : Finset (Fin 4 → ZMod 2) | IsKummerBadOrbifoldDeletion D} = 65228 := by
  refine ⟨And.right,fun counts => ⟨?_,counts⟩⟩
  intro X _ U d G hn hr hp hs hg
  apply sphere_core U d G hn hr hp _ hg
  intro x hx
  obtain ⟨S,hsS,_,_,hnx,_,e⟩ := hs x hx
  exact ⟨S,hsS,hnx,e⟩

theorem good_full_bad_split (D : Finset (Fin 4 → ZMod 2)) :
    IsKummerGoodOrbifoldDeletion Finset.univ ∧ ¬ IsKummerGoodOrbifoldDeletion ∅ ∧
    (D.Nonempty ↔ IsKummerGoodOrbifoldDeletion D ∨ IsKummerBadOrbifoldDeletion D) := by
  classical
  refine ⟨⟨Finset.univ_nonempty,by simp⟩,fun h => Finset.not_nonempty_empty h.1,?_⟩
  constructor
  · intro hd
    exact (em (IsKummerGoodOrbifoldDeletion D)).imp_right (fun hn => ⟨hd,hn⟩)
  · exact fun h => h.elim And.left And.left

def boolModel (L : NonAffineK3ADELatticeSpec) (flat : Bool) : NonAffineK3ADEGeometricModel Bool where
  lattice := L
  U := univ
  d_U := fun x y => if flat = true ∨ x = y then 0 else 1
  hd_refl := by simp
  hd_symm := by intro x y; cases flat <;> cases x <;> cases y <;> norm_num
  hd_nonneg := by intro x y; split <;> norm_num
  hd_triangle := by intro x y z; cases flat <;> cases x <;> cases y <;> cases z <;> norm_num
  hU_nonempty := univ_nonempty

theorem same_lattice_opposite_answers : ∃ L : NonAffineK3ADELatticeSpec,
    SmoothLocusZeroDist (boolModel L true).U (boolModel L true).d_U ∧
    ¬ SmoothLocusZeroDist (boolModel L false).U (boolModel L false).d_U := by
  obtain ⟨L⟩ := stub_satisfier_check.2.1
  refine ⟨L,?_,?_⟩
  · refine ⟨univ_nonempty,(boolModel L true).hd_refl,(boolModel L true).hd_nonneg,?_⟩
    intro x _
    refine ⟨!x,mem_univ _,mem_univ _,?_,?_⟩
    · cases x <;> decide
    · simp [boolModel]
  · intro h
    obtain ⟨y,_,_,hy,hdy⟩ := h.2.2.2 true (mem_univ _)
    simp [boolModel,hy] at hdy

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

theorem log_height_probe (h : BombieriLangHeights.Arithmetic.LogarithmicHeights.Special) :
    (Target_W5_08_LogarithmicSpecialToHyperbolic ↔ BombieriLangHeights.Arithmetic.LogarithmicHeights.Hyperbolic) := by
  fail_if_success have e : BombieriLangHeights.Arithmetic.LogarithmicHeights.Hyperbolic := h
  exact ⟨fun t => t h,fun c _ => c⟩
end Checks08
```

</details>

<details>
<summary>ProbeLattice.lean · 1 named proofs</summary>

SHA-256 `ba85495197ea84d3b37176b11b80db8266d1e615e206f2a0e0abb215f477bd55`.

```lean
import GateA_W5_08_Geom_K3ADE_And_R8R9_Spec
open GateA_W5_08
namespace ChecksLattice

def M : Matrix (Fin 3) (Fin 3) ℤ := !![2,0,0; 0,2,0; 0,0,-2]
def b0 : Fin 3 → ℤ := ![1,0,0]
def b1 : Fin 3 → ℤ := ![0,1,0]
def b2 : Fin 3 → ℤ := ![0,0,1]
def badSignature : NonAffineK3ADELatticeSpec where
  ρ := 3
  hρ_ge_two := by decide
  hρ_le_twenty := by decide
  isEnriquesQuotient := true
  nsMatrix := M
  hns_symm := by decide
  H := b0
  hH_big := by decide
  k := 1
  hk_pos := by decide
  adeRoots := fun _ => b2
  hade_self_neg_two := by decide
  hade_offdiag_nonneg := by intro x y h; exact (h (Subsingleton.elim _ _)).elim
  hH_contracts_ade := by decide
  hade_neg_def := by
    intro c hc
    have h : c 0 ≠ 0 := fun hz => hc (by funext i; fin_cases i; exact hz)
    have hsq := sq_pos_of_ne_zero h
    simp [latticePairing,M,b2,Fin.sum_univ_one,Fin.sum_univ_three]
    nlinarith

theorem two_positive_directions : badSignature.isEnriquesQuotient = true ∧
    badSignature.ρ = 3 ∧
    latticePairing badSignature.nsMatrix b0 b0 = 2 ∧
    latticePairing badSignature.nsMatrix b1 b1 = 2 ∧
    latticePairing badSignature.nsMatrix b0 b1 = 0 := by decide
end ChecksLattice
```

</details>

<details>
<summary>ProbeLimits.lean · 5 named proofs</summary>

SHA-256 `f713001bb45ddc9c4b954d4b909367bfea3e6abbb257d3af3eb8ea8cb8aab975`.

```lean
import ProbeB
import Probe08
open Wave14 GateA_W5_08
noncomputable section
namespace ChecksLimits
theorem positive_d_in_minimality :
    (fun j => (0:ℤ)*e₀ 1 j) ∈ starOrder (![2] : Fin 1 → ℕ) ∧
    ¬ (Finset.univ.lcm (![2]: Fin 1 → ℕ) ≤ 0) := by
  exact ⟨(starOrder_idempotent_denom_iff _ _).2 (dvd_zero _), by decide⟩

theorem fixedness_and_contract_controls :
    let v : Fin 1 → ℝ := fun _ => 1
    let I : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
    0 < dotProduct v (I.mulVec v) ∧
    Z.mulVec v ≠ v ∧
    dotProduct (Z.mulVec v) (I.mulVec (Z.mulVec v)) ≤ (0:ℝ)^2 * dotProduct v (I.mulVec v) ∧
    I.mulVec v = v ∧
    ¬ dotProduct (I.mulVec v) (I.mulVec (I.mulVec v)) ≤ (0:ℝ)^2 * dotProduct v (I.mulVec v) := by
  dsimp only
  simp [dotProduct]
  exact fun e => by have h := congrFun e 0; norm_num at h

theorem nested_quotient_zero {G : Type*} [Group G] [Fintype G] {H J : Subgroup G} (h : H ≤ J) :
    Module.finrank ℂ (EffectiveQuotient H J) = 0 := by
  have ht := compositum_dim_identity H J
  have he := congrArg (fun S : Subgroup G => Module.finrank ℂ (rightInv S)) (inf_eq_left.mpr h)
  have hj := congrArg (fun S : Subgroup G => Module.finrank ℂ (rightInv S)) (sup_eq_right.mpr h)
  omega

theorem r9_forces_finite (a : Target_W5_08_FullArrow_R9) (h : UniformBombieriLang.Statement)
    (F : Type) [Field F] [NumberField F] (C : UniformMordellCount.Arithmetic.SmoothCurve F)
    (hg : 2 ≤ C.genus) : Finite C.Point := by
  have hb := a h F C hg
  exact ENat.card_lt_top.mp (hb.trans_lt (ENat.natCast_lt_top _))

theorem genus_reducible_controls (G : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) (hr : ¬ Irreducible G) :
    ¬ EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight G ∧ ¬ EffectiveMordell.HasModel G :=
  ⟨fun h => hr h.1, fun h => hr h.1⟩
end ChecksLimits
```

</details>

<details>
<summary>Independent Kummer enumeration</summary>

The bits of a nonzero mask encode the deleted points. Four-bit XOR implements addition in the specified vector space. The loop tests the frozen predicate on every deletion.

```python
from collections import Counter
from itertools import combinations

good = Counter()
for deletion in range(1, 1 << 16):
    kept = [v for v in range(16) if ((deletion >> v) & 1) == 0]
    if all(((deletion >> (x ^ y ^ z)) & 1) == 0
           for x, y, z in combinations(kept, 3)):
        good[len(kept)] += 1
assert good == {0: 1, 1: 16, 2: 120, 4: 140, 8: 30}
assert 65535 - sum(good.values()) == 65228
```

</details>
