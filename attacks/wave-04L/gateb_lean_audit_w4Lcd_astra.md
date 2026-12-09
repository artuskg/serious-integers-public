# Gate B audit 2 for W4L-c1, d2, d3, d4 and c4r

**PASS on the five pinned Lean objects. QUALIFY the scope of the mathematical claims.** At commit `148e2a06e72c1d768df46dce9d34b39fd9efaf5b`, all five unchanged sources compiled and all five objects passed kernel replay. All **116 named theorems** passed the axiom and archive-endpoint checks. The six c1 exports match their locked types. The four helper modules establish the statements below. The strongest qualification concerns B39, where even a pure power of two satisfies the hypotheses of the advertised odd-part bound. [Audit protocol](../../tools/spec_integrity_checklist.md#L28-L40)

| Candidate | Kernel and axioms | PROVED / PASS | QUALIFIED / NARROWED |
|---|---|---|---|
| W4L-c1 | PASS | Two Skolem clauses, one Subspace specialization, two numerical comparisons, and Roth applied to Ridout at the empty set | Two conditional exports retain their archive premises. Mordell compares scalars at one normalization. Ridout with nonempty `S` and the full Skolem statement exceed the exported types. |
| W4L-d2 | PASS | The linear contraction iff, all 25 orthogonality entries, six pointwise character identities, the trace and geometric-sum bounds | The character results concern specified arrays. Identifying them with actual representations, conjugacy classes and induced characters of `A₅` requires a separate bridge. |
| W4L-d3 | PASS | A pointwise cofactor inequality, the old lattice quotient, a product identity with two numerical fixtures, and the marked and quartic inequalities | `b` may be even. Family growth and the new quotient isomorphism are absent. Equal cardinalities alone leave the group structure undetermined. |
| W4L-d4 | PASS | Grid injectivity and cardinality in the stated range, both fourth-power energy inequalities, matrix commutators, and the Fermat cubic restriction | The energy bounds need containment alone. The line-contact dimension claim is arithmetic. The example supplies one explicit cubic and line. |
| W4L-c4r | PASS | Natural-number contact bounds, `Φ₇`, an integral Smith certificate, four positive-exponent root counts, cone fibers and one no-lift theorem | At exponent zero the count is 1. Additive 2-torsion differs from multiplicative square roots. The submitted no-lift statement quantifies over entire lifts of one prescribed map. |

These are Astra's compile, axiom and adversarial findings. The pinned c1 dispatch records the six signature locks. The four standalone helper returns have prose dispatches. I found no separate pre-dispatch Lean signature stub for these four in the pinned tree. The protocol assigns the independent prose alignment and core-wall judgments to separate reviewers. Within this audit, `[lean-direct]` applies to the exact archive clauses and locked comparisons identified below, and `[lean-helper]` describes the four standalone modules. [Tagging criteria](../../tools/spec_integrity_checklist.md#L28-L40)

## Build, dependency identity and kernel replay

The source for each build came from its Git blob at the full commit above. The shared checkout advanced to `aa1b19e6cbf1` during the audit. The pinned blob, working file and scratch compiler input for each audited source still had identical bytes at handoff. All seven archive sources also matched the source copies and SHA-256 receipts beside the supplied archive library. Their only import is `Mathlib`. Separate recompilation reproduced **each supplied archive object byte for byte**. The candidates actually imported the supplied objects. The two extra Mordell source checks below use a separate driver.

Lean reported `4.34.1` for `arm64-apple-darwin24.6.0`, release commit `5045d0056413266e57c625dcd7c365b10e377c52`. The clean Mathlib source checkout and provisioned lock both gave `d13f23b723b8a846827a245b89c10fc7d3f11612`. SHA-256 matched the successful build receipts for **8,908 public objects across eight packages**, including 8,530 Mathlib objects. The compiler, checker and root Mathlib hashes follow.

| Artifact | SHA-256 |
| --- | --- |
| `lean` | `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554` |
| `leanchecker` | `cfde41cb11dde58c84e9c60c551fd104bb2fc1104ad44dca932a923120272a35` |
| `Mathlib.olean` | `14aeb8d4c69f45d6d9a29adf04bb5fa23de9a50e1ca7afe3e26316abc69146fe` |

Each module had its original basename. The search path put the fresh scratch objects first, the supplied archive library second and the pinned packages third. The build command was `lean -j2 --json --root="$SRC" -o "$LIB/$MODULE.olean" "$SRC/$MODULE.lean"`. Replay used `leanchecker -v "$MODULE"` on that object. An initial checker launch found the system toolchain selector when it invoked its child `lean`. Putting the pinned binary directory first on `PATH` resolved the launcher error. The five successful replays each named the expected module and produced empty standard error.

| Candidate | Source SHA-256 | Replayed object SHA-256 | Compile s | Replay s | Warnings |
| --- | --- | --- | --- | --- | --- |
| [DirectArrow_Constants_Skolem_Roth](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean) | `e985a198ef2d92e757a19aa2a2e2a3f5a5f9c0bb1864622504a7b381a9898362` | `162ad9ce162a6a4bbe9eb8a174494ab5cbc1a6f90dfe3c47b177ebf70704c36f` | 5.14 | 9.51 | 2 |
| [Wave14_A5_Bulk_And_Characters_Formal](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean) | `6266f9df7b68cf98b715010b97203dc1c59fb2261f65d71b02cb34fe94ca2d18` | `ff1d03883eaf0019aa29ba307e03548995ec79fbfba03391f27a286f427e68c5` | 5.10 | 9.55 | 0 |
| [Wave14_Frey_Dyadic_OldNew_Formal](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean) | `ade954a8935e3a4d49c669b5799d24666f9816f4fdb774e77aa3bc2bb7beaecd` | `300621de67587fbf2a9b070b01d6793cc5dc5dc933afbe93bf41324f9c3d747d` | 5.10 | 9.51 | 0 |
| [Wave14_HMD_Symplectic_Hyperbolic_Formal](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean) | `6637103aa7ef809ff096bd4238eb23dc2229d93c213fe42dba51c0edf0a6483a` | `726031a6d679413f621f683610e1cee287f2387882bdf9c1963aa8b6c2a5c8c0` | 6.32 | 5.92 | 2 |
| [Wave14_Geom_Hyperbolicity_Formal](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean) | `a6eaf2c02c312ff4036aaf1e049746ea39c4f0c42a86ccc9bde346e2d8965618` | `d78d8ff1bac7a4f5a3d5e1a6a97e40b23c170f84fa7c9eb9296c387d57ec3698` | 9.35 | 5.99 | 28 |

The seven direct archive imports follow. Each rebuild produced its expected archive placeholder warning and exited 0.

| Imported archive | Source SHA-256 | Supplied and reproduced object SHA-256 |
| --- | --- | --- |
| [SkolemPositivity](../../statements_only/statements_only/SkolemPositivity.lean) | `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7` | `abfe72ec910222bf4085822c570483832aa4548c0ac26ee7f494153fbb7324c1` |
| [SkolemProblem](../../statements_only/statements_only/SkolemProblem.lean) | `5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b` | `c7fa416c0cf697d3ff7ec2a6ce0fed6e8622ec60791f05d3afccea0c2058c79a` |
| [EffectiveSubspace](../../statements_only/statements_only/EffectiveSubspace.lean) | `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7` | `1a07347bac4b91f629e8f3a7f8d049e5af915b1c7a09c0596124cc2507262149` |
| [AbcInequalityRationals](../../statements_only/statements_only/AbcInequalityRationals.lean) | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` | `d6125c756d093a6c503366be4f3a68024a94689b6e7ffab9159cced9a9dfd3db` |
| [SzpiroConjecture](../../statements_only/statements_only/SzpiroConjecture.lean) | `5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d` | `d5e127c9aa63b066d2cb09224140de65595de46780756b1df8844833a525ecef` |
| [EffectiveRoth](../../statements_only/statements_only/EffectiveRoth.lean) | `c7f5da17aac794d893f722db38bf2534de79d57581eecdd2e53d6f3cf576f548` | `fe17c0b98dbbcdc65be1e3c873780448bd8fd349f2f6ad9fd21a81f67f1adb48` |
| [EffectiveRidout](../../statements_only/statements_only/EffectiveRidout.lean) | `ce500f6345c95ab8eecc511ab8f7e1187b9ef841be0f943d21fb9b71f4e27a2d` | `433f546e85a5dc4b105bf3521e6719b3540619e091218e58e9c2c3f8c3ed9973` |

The two further archives were read only by the supplemental Mordell RHS driver. Both were also rebuilt and matched their supplied objects. They are absent from the candidate import closure.

| Supplemental archive | Source SHA-256 | Supplied and reproduced object SHA-256 |
| --- | --- | --- |
| [EffectiveMordell](../../statements_only/statements_only/EffectiveMordell.lean) | `ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a` | `3fd567810eb1710abc31ec9734dff6057939ab7f708830de21a40ab4c26c4d22` |
| [EffectiveMordellSharp](../../statements_only/statements_only/EffectiveMordellSharp.lean) | `4f9466274fd650396006e1d18a877d755c09e73ea7d721bc511311e0a1590566` | `cbc9e4d195a672772b7ba26429737f9151fd1e2b07e6b8054145de4eb220203a` |

The 32 candidate warnings comprised two exponent-simplifier limits in c1 (420 and 16000), two unused-variable notices in d4 (`hq` and `hb`), and 28 tactic or style diagnostics in c4r. There were zero candidate errors and zero placeholder warnings. The source uses symbolic bounds at the large exponents. [Constant comparisons](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L297-L383) · [Grid hypotheses](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L117-L129) · [Cyclotomic proof alternatives](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L80-L114)

## Exhaustive axiom and endpoint checks

A separate Lean driver enumerated each loaded module's serialized `constNames`, recovered its checked declarations and issued `#print axioms` on its actual kernel names. This includes the mangled private names, generated proof terms and definitions. A second pass matched every source `theorem` or `lemma` to exactly one theorem-kind record. The five modules contain **100 public and 16 private source theorems**, of which 58 are named positive or negative witness declarations. The complete per-theorem results appear at the end of this report.

| Candidate | Public | Private | Named | Named witnesses | Stored theorem-kind | All stored |
| --- | --- | --- | --- | --- | --- | --- |
| W4L-c1 | 6 | 16 | 22 | 0 | 43 | 51 |
| W4L-d2 | 14 | 0 | 14 | 8 | 14 | 24 |
| W4L-d3 | 17 | 0 | 17 | 8 | 22 | 26 |
| W4L-d4 | 15 | 0 | 15 | 8 | 41 | 49 |
| W4L-c4r | 48 | 0 | 48 | 34 | 109 | 121 |
| **Total** | 100 | 16 | 116 | 58 | 229 | 271 |

The 271 records comprise 229 theorem-kind constants and 42 other declarations. All 271 passed. Across the 116 named theorems, 100 use `propext`, `Classical.choice` and `Quot.sound` together, 12 use only `propext`, three use `propext` and `Quot.sound`, and one is axiom-free. The union contains **zero `sorryAx` and zero custom axioms**.

The endpoint check separately walked constant references from types and values in the checked environment, recursively through the candidate and archive modules. It also checked module membership against all 41 released names. Exactly the seven designated archives were reachable as imports. Upstream Lean and Mathlib modules precede those imports. **Zero of 271 candidate declarations reached an archived `.statement`**. The positive traversal control, a scratch theorem whose proof was `EffectiveRoth.statement`, reached that precise endpoint. On **all seven archived `.statement` controls**, `#print axioms` returned `propext`, `Classical.choice`, `Quot.sound` **and `sorryAx`**. The deliberate controls were defined or queried only by the diagnostic driver.

## W4L-c1 — six exact types and their mathematical scope

`ExactTypes.lean` independently elaborated each expected proposition against the imported archive names, compared it by definitional equality with the export's complete type, and declared a fresh theorem of that exact type with the bare export as its proof. All six comparisons and all six kernel declarations passed. The expected signatures came from the dispatch lock and archive definitions. For Ridout the driver also specialized the actual `RidoutWith ridoutExplicit` telescope to `∅`, discharged its empty prime condition and type-checked the remaining proof telescope against the c1 export. [Six locked signatures](web_ui_prompts/prompt_w4L_c1_56pro_constants_skolem_roth_lean.md#L20-L51) · [Ridout bound and quantifiers](../../statements_only/statements_only/EffectiveRidout.lean#L28-L46)

| Export | Type-checked result and anti-vacuity finding |
|---|---|
| `skolemPositivity_implies_positivityDecision` | The ninth conjunct `positivitySimple` of `SkolemPositivity.Statement` is definitionally equal (`rfl`) to `SkolemProblem…positivityDecision`. Its decision is for simple-list recurrences. Scratch proved `[1]` is a simple coefficient list with any singleton initial value `u` and gives the constant sequence `u`. Initial values 1 and −1 distinguish the two answers. The full source statement is an explicit premise. [Archive conjunct](../../statements_only/statements_only/SkolemPositivity.lean#L185-L213) · [Target clause and full conjunction](../../statements_only/statements_only/SkolemProblem.lean#L145-L181) |
| `skolemProblem_computable_skolemExplicit` | Unconditional `Computable₂` of the archived function, for all two natural inputs. The six private arithmetic definitions implement the primitive-recursion construction. `skolemUncurried_eq` identifies its output with the archive function by `rfl` on a pair. Computability supplies no zero bound or decision theorem for recurrences by itself. [Function and distinct bound clause](../../statements_only/statements_only/SkolemProblem.lean#L94-L108) · [Proof](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L230-L254) |
| `effectiveSubspace_singleBound_eq_S0` | `singleBound 2 3 1 0 = 2^(96^76 * 2^14)`. The factors are `16(2+3+1)=96`, `3·2+70=76` and `2^7·1^6·(log₂ 2+1)^7=2^14`. This is one exact evaluation of the archive definition. [Archive](../../statements_only/statements_only/EffectiveSubspace.lean#L48-L53) · [Proof](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L256-L269) |
| `szpiro_overRationals_tower_gt_abcRationals` | For every natural `n`, the height-three towers use seeds `12n+90` and `12((6n+5)+5)+90`, in strict ascending order. Two private lemmas identify the recursions and prove strict monotonicity. The full Szpiro bound also takes a curve, conductor and `sizeRoot`. [Proof](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L271-L295) · [ABC parameter](../../statements_only/statements_only/AbcInequalityRationals.lean#L38-L47) · [Szpiro parameter](../../statements_only/statements_only/SzpiroConjecture.lean#L170-L186) |
| `mordellSharp_gt_mordell_at_1_5` | The locked type is the closed natural inequality `75^(2·10^9) + 75^(4·10^16) < 5^(2^420)`. Its type contains no Mordell declaration. A separate kernel proof extracted the two terminal RHS expressions from the unmodified Mordell predicates and proved the real comparison at `K=ℚ, d=1, δ=5, H=0`. Here `discr ℚ=1` and `fieldTerm ℚ=1`. This identifies the actual scalar specialization. It provides neither a model satisfying the curve hypotheses nor a uniform bound comparison. With `δ=1` the bare scalar ordering reverses since the old sum has two positive integer summands and the sharp scalar is 1. [Export](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L297-L322) · [Plane height RHS](../../statements_only/statements_only/EffectiveMordell.lean#L47-L52) · [All-degrees Mordell RHS](../../statements_only/statements_only/EffectiveMordellSharp.lean#L99-L105) |
| `effectiveRoth_implies_emptyS_ridout` | `EffectiveRoth.Statement` implies exactly the empty-place Ridout specialization with the original binders for `d,t,f,α,x,y`, degree, irreducibility, root, nonzero numerator, positive denominator, coprimality and log threshold. A scratch strengthening drops `x≠0` and `IsCoprime x y` together. For every `t` the inner hypotheses are inhabited by `f=X²−2`, `α=√2`, `x=1` and a positive integral `y` larger than the exponential of the threshold. This witnesses the arithmetic antecedents while retaining Roth as an assumption. At `S={2}, x=1, y=2` the local product is `1/2` and `logSum` is positive. This last calculation distinguishes the formulas independently of any assertion that this small `y` meets the threshold. [Export and proof](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L405-L447) · [Roth premise](../../statements_only/statements_only/EffectiveRoth.lean#L12-L27) |

The 16 private theorems cover the pairwise identification with the archive, primitive recursion for factorial, powers and the component functions, the symbolic `singleBound` calculation, equality and monotonicity of the towers, the comparison of large powers, threshold domination and positivity of the coefficient norm. The hypotheses of the two scalar comparison lemmas admit further weakening. For `75^e₁+75^e₂<5^K` the weak inequalities `e₁≤e₂` and `1+3e₂≤K` suffice. For threshold domination alone `d≥2` can be removed. With `s=d+t+2≥2` the Roth exponent is at most `s^(64+6+10)`, still at most the Ridout exponent. Degree at least two remains part of the Roth inference. The zero polynomial has coefficient norm zero, which tests the nonzero premise of the norm lemma. No new predicate or structure was introduced by c1. [Private recursions](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L25-L247) · [Private bounds](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L297-L403)

## W4L-d2 — contraction, character data, trace and augmentation

| Source family | PROVED / PASS | Witness and adversarial result |
|---|---|---|
| B36 bulk contraction | The domination inequality gives kernel inclusion, a well-defined contraction on the range, and extension by orthogonal projection. The converse evaluates a global contraction on `D u`. | The source witnesses use `D=2I, F=I, L=I/2` in the plane and `D=I, F=2I` on the real line. Zero maps satisfy the iff, while these two fixtures test both directions with nonzero maps. A scratch proof removed all three finite-dimensional assumptions under the single condition that `range D` admits an orthogonal projection. It uses an algebraic domain and a normed additive codomain with a real module structure. [Theorem and witnesses](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L7-L80) |
| B09/B25 character table | In the pair arithmetic `φ²=φ+1`, the two sums equal 60, the 25 ordered scalar products give the diagonal matrix with diagonal 60, and the six displayed identities hold at every class index. | The source pair cancels its second coordinate on all five classes, while one of the two rows has second coordinate 1 at class 3. They test conjugate pairing. Swapping those two rows preserves all orthogonality equations while changing the labelled value. Changing only entry `(1,3)` to its conjugate makes the inner product with row 0 equal `(12,−24)`. The Lean objects contain arrays and weights. A group action, irreducible representations, induction and an analytic Artin conclusion would require additional objects. [Data, equations and witnesses](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L82-L133) |
| Unitary trace | The triangle inequality applies to a list of unit-modulus complex scalars. The all-ones pair attains 2 and the singleton 2 violates the bound 1. | The scratch certificate proves the same bound for `‖λᵢ‖≤1`. The zero list in dimension two lies in this larger domain. The source statement takes scalars as input. [Source](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L135-L149) |
| Cyclotomic augmentation | A nonidentity `n`th root gives zero geometric sum. At `n=2`, `ζ=−1` gives zero and `ζ=1` gives two. | The premise `1≤n` can be deleted because `n=0` gives the empty sum. Source `ζⁿ=1` still matters for positive length. With `n=2, ζ=2` the sum is 3. [Source](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L151-L166) |

## W4L-d3 — the Frey cofactor and the two lattice quotients

**B39.** The theorem cancels `4^q` from an assumed lower bound and uses `m_f=2^a b` with `a≤2q+A`. The source's positive instance has `q=5, N=726, a=10, C=1, A=0, b=1000`. In particular, **its own “odd part” is even**. The negative instance takes `a=110, b=1` and genuinely violates the conclusion after removing the cap. The auxiliary two-sided bounds for `log 1452` justify the numerical instances. [Inequality and both witnesses](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L5-L63)

The scratch inequality holds for all real `C` and natural `q,N` after removing `_hC`, `_hN`, `5≤q` and `2≤N`. When the denominator vanishes, Lean's division gives zero. For positive `q,N` the logarithm is positive and the usual cancellation works. These hypotheses still describe the intended positive growth regime. Oddness of `b`, exactness of the 2-adic valuation and primality of `q` are all absent from the submitted type. No Frey curve or conductor construction supplies `N` or `m_f` in this module.

Two families isolate the interpretation. For every `q≥5`, put `N=6(2q+1)²`, `a=A=0`. With `C=1`, choose `k` so large that `m_f=b=2^(k+1)` exceeds the input lower bound. All the original premises hold and the actual odd part of `m_f` is 1 throughout. Alternatively, let `m_f=b=1` and take `C=q log(2N)/(N4^q)>0`. The premises hold for every `q` with this varying `C`. Any growth inference for `b` needs a uniform positive lower constant and a controlled cap. A genuine odd-part theorem also needs `Odd b` or an exact valuation. The pinned source contains the pointwise inequality. Its dispatch also requested monotonicity or divergence. The proposed intermediate quotient `6(2q+1)²/log(2N)` can be at most 1 for arbitrarily large `q`, by choosing `N` sufficiently large. This counterexample concerns that intermediate quotient. The bound with numerator `N` remains valid. [Dispatch](web_ui_prompts/prompt_w4L_d3_56pro_frey_dyadic_oldnew_formal_lean.md#L14-L25)

**B40.** Coordinate reduction is surjective and the defined lattice is its kernel. The induced additive equivalence gives the old quotient and its finite index `de`. The positive-modulus assumptions secure the finite interpretation. The numerical `Nat.card` equality also holds at zero moduli under Lean's infinite-cardinality convention. The product proof only needs the separate conditions `d∣m` and `e∣m`. The instance `(m,d,e)=(12,3,4)` satisfies these without `d∣e`. Keeping only `e∣m` can fail at `(12,5,6)`. The source witness for dropping `e∣m` gives `96≠144` at `(12,2,8)`. [Quotient, product and fixtures](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L65-L107)

The two fixtures calculate `(2,4)` at `m=128` and `(576,2304)` at `m=368640`. No level, elliptic curve or new-lattice quotient appears in their types. The dispatch explicitly asks for `new_quotient_equiv`. The source stops at the old quotient and the product of orders. A scratch counterexample distinguishes additive groups of order four. Every element in `ZMod 2 × ZMod 2` doubles to zero, whereas 1 in `ZMod 4` does not. Thus the numerical certificate cannot establish the missing new Smith factors on its own. [Requested new quotient](web_ui_prompts/prompt_w4L_d3_56pro_frey_dyadic_oldnew_formal_lean.md#L27-L38)

**B58.** The dyadic-charge implication is a real linear inequality with the comparison and strict gap as inputs. Its positive witness takes nonzero `D,E`, and its negative witness takes `gap=0`. Scratch also attains equality at `gap=−log 2`, so a weak gap cannot force the strict conclusion. The quartic is **defined** as `6(r²−r+1)²`. The values 54 and 294, the real minimum `27/8` (attained at `r=1/2`), and the mod-7 zeros at 3 and 5 are exact. In characteristics 2 and 3 the same polynomial vanishes identically. Identification with a geometric determinant or an integral 7-adic valuation requires further input. [Charge and quartic witnesses](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L109-L147)

## W4L-d4 — grid energy, commutators and line contact

**B65.** For `hmdMap(i,j)=q^i(2j+1)` the source proves injectivity and `|grid|=rs` from primality and `2s<q`. The scratch proof needs only `q>0` and `2s≤q` for this certificate. Odd positive digits are strictly below `q` under the latter bound, so an equality with unequal powers of `q` would make a smaller positive digit divisible by `q`. The submitted positive fixture has `(r,s,q)=(2,4,17)` and eight elements. The negative fixture keeps `q=3` prime and loses separation because `3⁰·3=3¹·1` and the cardinality drops from four to three. The composite case `(2,2,4)` has four elements. [Grid, map and witnesses](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L8-L68)

**Both energy estimates hold for every natural `r,s,q` and every subset `U⊆grid`**, including the empty subset and colliding grids. The source proof chooses one representation of each element. Finite collision counting on equal-row pairs proves `2r³s·E₊(U) ≥ |U|⁴`. Bounding the full product image proves `2rs²·E×(U) ≥ |U|⁴`. Neither proof needs unique representations. In scratch, deleting `hq`, `hb` and `hne` leaves the positive-size proof intact. If `r=0` or `s=0`, containment forces `U=∅` and both bounds read `0≥0`. Thus the factor `4s<q` has no role in these inequalities. The displayed constants are verified bounds. Optimality is a separate question. [Collision lemma and energy proofs](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L70-L189)

The source checks `U={1,3}` with both energies 6. At `r=s=1,q=5` the outside set `{1,2,3,4,5}` violates **both** inequalities, with all other source hypotheses satisfied. The auxiliary collision lemma has no dedicated source witness pair. Scratch attains equality with the identity on a two-element set and makes the lemma false by taking a singleton source and an empty target. [Energy witnesses](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L191-L200)

**B33.** Over any commutative ring the explicit two-by-two matrices give `c²=1`, `T(t)T(−t)=1` and commutator `T(−2t)`. Modulo 5 it reaches the nonidentity `T(1)`. Modulo 2 the whole family is identity. The scratch converse shows that reaching every `T(s)` is equivalent to `IsUnit (2:R)` because the `(0,1)` entry at `s=1` gives an inverse of 2. This certifies the displayed transvection family. An ambient symplectic group generation statement would need further data. [Commutator and witnesses](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L204-L263)

**B71.** On naturals `d≤n+1` alone implies `d−2≤n−1`, including truncated-subtraction edge cases. The example `n=2,d=4` genuinely breaks the inequality after dropping the upper bound. Separately, restricting the explicit Fermat cubic to `(s,t,−t)` gives `s³` for every `s,t∈ℂ`, hence its zero locus on that parametrization is `s=0` and `(1,z,−z)` avoids it. This is one projective contact point after projectivizing. The source's paired positive conjoins size data `n=3,d=4` and a fact about this plane cubic. It supplies no quartic surface or universal incidence theorem. As a perturbation, the cubic `X³+Y³+2Z³` vanishes on the same line at `(1,1,−1)`. [Dimension, cubic and paired witnesses](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L265-L288)

## W4L-c4r — contact arithmetic, antireflex kernels and the quotient disc

| Family | PROVED / PASS | What the Layer-2 tests distinguish |
|---|---|---|
| B63 Wronskian and level-7 span | `4(N−2)≤3N ↔ N≤8` includes the truncated cases `N=0,1`. The boundary is sharp at 8. The three span implications follow from `s(7−r+1)≤7r`. The scratch proof allows `r=0` because the bound then forces `s=0`. | At `N=9` both sides of the iff are false. This is a boundary instance of a true equivalence. The valid `(s,r)=(4,3)` and invalid `(3,2)` do isolate the span constraint. The two `level7_plucker…` witnesses near the end re-export this same pair. No curve, Wronskian or span object occurs in the arithmetic types. [Cutoff and span](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L22-L66) · [Aliases](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L879-L888) |
| `level8_quartic_identity` | The permitted level-7 alternative proves irreducibility and degree six of `Φ₇` over ℚ, its explicit coefficients, `X⁷−1=(X−1)Φ₇`, and `(X−1)²∤X⁷−1`. | The positive sets `P=Φ₇` with `P(1)=7`. Changing `P` to `Φ₇+1` breaks factorization. The level-8 contact identity and a separate level-7 resultant are outside this certificate. [Source](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L68-L132) · [Alternative in dispatch](web_ui_prompts/prompt_w4L_c4r_56pro_geom_hyperbolicity_formal_lean.md#L14-L22) |
| B68 Smith form | Over ℤ the specific matrices have `det M=2` and `det U=det V=1`, and `UMV=diag(1,2)`. This is an integral unimodular certificate for this matrix. | The source evaluates `M(1,1)=(0,2)`. Changing its lower-right coefficient to 2 changes the determinant to 3 and breaks the certificate. Scratch keeps determinant 2 with `A=diag(1,2)` and finds that these fixed `U,V` do not put `A` into the same displayed diagonal. The arithmetic certificate has no quartic CM field or reciprocity map among its inputs. [Smith form and fixtures](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L134-L175) |
| Additive and multiplicative kernels | The matrix kernel has `x=y, 2x=0`. The unit-pair map has `u=v, u²=1` with an explicit equivalence of subtypes. The latter equivalence of equations works even in an arbitrary group. | The additive source pair uses `(2,2)` modulo 4 and a perturbed matrix with two equal rows. The unit-pair tests use `(−1,−1)` over ℤ and equal rational units 2 after dropping `uv=1`. Modulo 8 the additive diagonal kernel has two possibilities for `x` while `μ₂` has four. Modulo 3 the additive kernel is trivial and `μ₂` has two elements. [Additive](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L177-L217) · [Multiplicative](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L219-L262) |
| `card_mu2_zmod_prime_pow` and its components | For `a≥1`, odd primes give 2 roots. For `p=2` the answers at `a=1`, `a=2` and `a≥3` are 1, 2 and 4. In the last case the proof constructs the distinct residues `±1, 2^(a−1)±1`. | The positive/negative fixtures test 9 versus 2, 2 versus 4, 4 versus 8, and `a≥3` versus `a=2`. The aggregate fixture covers all four regimes and the composite 15 has four roots. At `a=0` every prime gives modulus 1 and one root. The unchanged right side would give 4 for `p=2` and 2 for odd `p`. The corrected scratch formula puts `if a=0 then 1` first. Primality itself supplies `NeZero (p^a)`. The separate `mu2` definition requires finite nonzero modulus. [Odd and dyadic proofs](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L264-L375) · [Four residues and table](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L559-L620) · [All cardinality witnesses](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L622-L667) |
| `mu2_member_isUnit` | A root of `u²=1` is its own multiplicative inverse. | The source gives 8 and 0 modulo 9 as positive and negative tests. Scratch also exhibits the unit 2 modulo 9 outside `μ₂`, so membership is sufficient for being a unit and the converse fails. [Source](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L669-L684) |
| A₁ cone and fibers | Over ℂ, `π(z,w)=(z²,zw,w²)` is sign-invariant, its fibers are precisely sign orbits, and its image is exactly `uv=t²`. | The nontrivial fiber through `(1,2)` maps to `(1,2,4)`. Doubling the middle coordinate breaks the cone equation at `(1,1)`. These are statements about the explicit maps on complex points. [Source](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L686-L709) · [Fiber witnesses](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L786-L803) |

**Scope of the lift obstruction.** The submitted type rules out a single `f : ℂ → ℂ×ℂ` that is complex differentiable everywhere and satisfies `π(f(s))=(s,0,0)` everywhere. Its derivative argument only uses the germ at zero. The source verifies that this curve lies in the cone, visits the vertex and is nonconstant. A set-theoretic lift exists by choosing square roots. The even curve `(s²,0,0)` has the polynomial lift `(s,0)` and still visits the vertex. The final named positive chooses `s=1` and reuses the same no-lift theorem. [Obstruction and set-theoretic lift](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L805-L857) · [Even lift and final witness](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L859-L896)

Two separate scratch theorems sharpen the distinction. First, differentiability at zero and agreement with the simple disc in a neighborhood already contradict uniqueness of the derivative of `g²=id`, where `g` is the first coordinate. Second, for the coordinate monomials `(sᵏ,0,0)` a germ lift whose first coordinate is analytic at zero exists **exactly when `k` is even**. If `g²=sᵏ` near zero, the analytic order gives `2 ord₀(g)=k`. If `k=2m` the polynomial pair `(sᵐ,0)` is an entire lift. In particular `k=3` is also obstructed. This parity result is for this monomial family. The submitted file contains the order-one obstruction and the order-two lift.

## Reproducing the independent checks

The scratch project is identified by `gateb-w4Lcd-astra-9c7f5e16`. Its `src` directory contains the original sources, all independent drivers and the adversarial proofs. Its `logs` directory contains the structured compiler responses, separate checker output and exit receipts. The hash tables identify the exact artifacts independently of their location. The axiom driver inlines no candidate proofs. For premise-deletion tests the adversarial drivers re-elaborate the proof with the premises removed, or prove the stronger statement independently. Neither method edits the candidate. All positive scratch results listed here compiled, passed separate kernel replay and have only standard axioms. The deliberately contaminated control is confined to `AuditAxioms`.

| Driver | Named theorems | Driver source SHA-256 | Compile s | Replay s |
| --- | --- | --- | --- | --- |
| `ExactTypes.lean` | 6 | `fbfec3e19e36e65dbd3d3741dd664ffff64ff6af1b3f52e521159aeb32de8878` | 4.64 | 8.90 |
| `AttackDirect.lean` | 8 | `0c3c7250870e948c48609d1806812aae65f93665adeedec65f01a3a3dcbfec69` | 27.12 | 8.96 |
| `AttackA5.lean` | 8 | `a02f9e22e9f89360028c30e7de01bbd6e2f1d0194f99726c5a9911cb05201306` | 26.32 | 5.06 |
| `AttackFrey.lean` | 11 | `a8f1664fe5807190f701da1162769a1af45f5b0da6ac2268e3f2d229010fba2c` | 27.09 | 5.02 |
| `AttackHMD.lean` | 9 | `f0b19b9e4e9ca0fcc1fa6a5421d56186250e4deccbc5072a9c6ed27bd068fe18` | 5.67 | 4.43 |
| `AttackGeom.lean` | 11 | `98288ba0d1df287932618fffaf985006cf3af0698d117d62fc6ab09e54e12bb0` | 26.32 | 4.67 |
| `MordellSource.lean` | 1 | `d201761b5ccd7bb1ce81be892c30d7c230e21fda5c55e39f2c8b11601ffaf13a` | 28.17 | 4.60 |

The path-free, normalized output of every candidate axiom query and its controls is preserved as `axioms-transcript.txt`, SHA-256 `652ddb83b00ea5dcf5d6fe315e2352f4b293ab797aa5ba440593e20f9af0aa94`. The five adversarial drivers contain 47 named proofs. With six exact-type witnesses and the archive RHS comparison, the scratch axiom check covered 54 additional theorems. Diagnostic source SHA-256 values are `007d88e525824be1606f4f80a15cf12c11e723da44e0054595977b7e2f67c42f` for the exhaustive candidate check and `2dc25139b6d4edc909136b0f7059c0f91341d333c0f7e86bf1bc9aecc18f12aa` for the supplemental check.

## Named-theorem axiom transcript

Each row gives the source declaration and the normalized result of its actual `#print axioms` call. `P` denotes `propext`, `C` denotes `Classical.choice`, `Q` denotes `Quot.sound`, and `∅` denotes no axioms. Source names in the four helper sections have namespace `Wave14`. The private c1 lines were queried by their full kernel identity.

### W4L-c1

| Line | Source name | Visibility | Axioms |
| --- | --- | --- | --- |
| [18](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L18) | `skolemPositivity_implies_positivityDecision` | public | PCQ |
| [48](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L48) | `skolemUncurried_eq` | private | P |
| [54](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L54) | `primrec_natFactorial` | private | PCQ |
| [69](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L69) | `primrec_natPow` | private | PCQ |
| [83](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L83) | `primrec_skolemF` | private | PCQ |
| [86](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L86) | `primrec_skolemP` | private | PCQ |
| [95](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L95) | `primrec_skolemR` | private | PCQ |
| [131](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L131) | `primrec_skolemSeed` | private | PCQ |
| [141](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L141) | `primrec_skolemTower4` | private | PCQ |
| [154](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L154) | `primrec_skolemT` | private | PCQ |
| [230](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L230) | `primrec_skolemUncurried` | private | PCQ |
| [249](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L249) | `skolemProblem_computable_skolemExplicit` | public | PCQ |
| [256](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L256) | `singleBound_eq_of` | private | P |
| [264](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L264) | `effectiveSubspace_singleBound_eq_S0` | public | P |
| [271](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L271) | `abc_szpiro_tower_eq` | private | P |
| [280](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L280) | `abc_tower_strictMono` | private | PCQ |
| [291](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L291) | `szpiro_overRationals_tower_gt_abcRationals` | public | PCQ |
| [297](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L297) | `mordellSharp_gt_gen` | private | PCQ |
| [312](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L312) | `mordellSharp_gt_mordell_at_1_5` | public | PCQ |
| [324](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L324) | `rothExplicitThreshold_le_ridoutExplicit` | private | PCQ |
| [385](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L385) | `coefficientNorm_one_le` | private | PCQ |
| [405](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L405) | `effectiveRoth_implies_emptyS_ridout` | public | PCQ |

### W4L-d2

| Line | Source name | Visibility | Axioms |
| --- | --- | --- | --- |
| [7](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L7) | `bulk_contraction_iff` | public | PCQ |
| [54](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L54) | `bulk_contraction_exists_nontrivial_satisfier` | public | PCQ |
| [74](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L74) | `bulk_contraction_counterexample_without_bound` | public | PCQ |
| [98](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L98) | `a5_order_eq_60` | public | PCQ |
| [102](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L102) | `a5_schur_orthogonality` | public | PCQ |
| [112](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L112) | `a5_brauer_artin_identities` | public | PCQ |
| [121](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L121) | `a5_exists_nontrivial_satisfier` | public | PCQ |
| [128](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L128) | `a5_counterexample_without_conjugate_pair` | public | P |
| [135](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L135) | `unitary_trace_le_dim` | public | PCQ |
| [141](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L141) | `unitary_trace_exists_nontrivial_satisfier` | public | PCQ |
| [146](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L146) | `unitary_trace_exists_counterexample_without_key_hyp` | public | PCQ |
| [151](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L151) | `cyclotomic_augmentation_zero` | public | PCQ |
| [158](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L158) | `cyclotomic_exists_nontrivial_satisfier` | public | PCQ |
| [163](../lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean#L163) | `cyclotomic_exists_counterexample_without_key_hyp` | public | PCQ |

### W4L-d3

| Line | Source name | Visibility | Axioms |
| --- | --- | --- | --- |
| [5](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L5) | `frey_odd_part_lower_bound` | public | PCQ |
| [29](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L29) | `frey_log_bounds` | public | PCQ |
| [36](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L36) | `frey_dichotomy_exists_nontrivial_satisfier` | public | PCQ |
| [46](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L46) | `frey_dichotomy_counterexample_without_dyadic_cap` | public | PCQ |
| [72](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L72) | `smithMap_surjective` | public | PQ |
| [82](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L82) | `old_quotient_card` | public | PCQ |
| [87](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L87) | `oldNew_product` | public | P |
| [95](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L95) | `oldNew_smith_frey_fixtures` | public | P |
| [100](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L100) | `oldNew_exists_nontrivial_satisfier` | public | P |
| [104](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L104) | `oldNew_counterexample_without_divisibility` | public | P |
| [109](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L109) | `marked_det_dyadic_charge` | public | PCQ |
| [115](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L115) | `marked_det_exists_nontrivial_satisfier` | public | PCQ |
| [122](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L122) | `marked_det_counterexample_without_rad_gap` | public | PCQ |
| [134](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L134) | `quartic_equal_depth_detector` | public | P |
| [137](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L137) | `quartic_real_lower_bound` | public | PCQ |
| [143](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L143) | `quartic_exists_nontrivial_satisfier` | public | PCQ |
| [146](../lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean#L146) | `quartic_counterexample_without_order` | public | PQ |

### W4L-d4

| Line | Source name | Visibility | Axioms |
| --- | --- | --- | --- |
| [22](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L22) | `hmdGrid_card` | public | PCQ |
| [63](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L63) | `hmdGrid_exists_nontrivial_satisfier` | public | PCQ |
| [66](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L66) | `hmdGrid_counterexample_without_prime_bound` | public | PCQ |
| [71](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L71) | `collision_bound` | public | PCQ |
| [117](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L117) | `hmd_subset_energy_lower_bounds` | public | PCQ |
| [191](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L191) | `hmd_energy_exists_nontrivial_satisfier` | public | PCQ |
| [197](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L197) | `hmd_energy_counterexample_without_containment` | public | PCQ |
| [210](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L210) | `symplectic_transvection_commutator` | public | PCQ |
| [225](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L225) | `symplectic_commutator_surjective_of_isUnit_two` | public | PCQ |
| [235](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L235) | `symplectic_exists_nontrivial_satisfier` | public | PCQ |
| [248](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L248) | `symplectic_counterexample_without_unit_two` | public | PCQ |
| [266](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L266) | `hypersurface_line_contact_dimension` | public | PQ |
| [271](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L271) | `cubic_complement_two_point_line` | public | PCQ |
| [281](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L281) | `b71_exists_nontrivial_satisfier` | public | PCQ |
| [287](../lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean#L287) | `b71_counterexample_without_degree_bound` | public | ∅ |

### W4L-c4r

| Line | Source name | Visibility | Axioms |
| --- | --- | --- | --- |
| [27](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L27) | `wronskian_total_contact_cutoff` | public | PCQ |
| [31](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L31) | `wronskian_total_contact_cutoff_exists_nontrivial_satisfier` | public | PCQ |
| [36](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L36) | `wronskian_total_contact_cutoff_exists_counterexample_without_key_hyp` | public | PCQ |
| [40](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L40) | `level7_plucker_span_exclusion` | public | PCQ |
| [58](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L58) | `level7_exists_nontrivial_satisfier` | public | PCQ |
| [63](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L63) | `level7_counterexample_without_plucker` | public | PCQ |
| [74](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L74) | `level8_quartic_identity` | public | PCQ |
| [115](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L115) | `level8_quartic_identity_exists_nontrivial_satisfier` | public | PCQ |
| [123](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L123) | `level8_quartic_identity_exists_counterexample_without_key_hyp` | public | PCQ |
| [142](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L142) | `antireflex_snf` | public | PCQ |
| [153](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L153) | `antireflex_snf_exists_nontrivial_satisfier` | public | PCQ |
| [161](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L161) | `antireflex_snf_exists_counterexample_without_key_hyp` | public | PCQ |
| [180](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L180) | `antireflex_kernel_eq_mu2` | public | PCQ |
| [201](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L201) | `antireflex_kernel_eq_mu2_exists_nontrivial_satisfier` | public | PCQ |
| [210](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L210) | `antireflex_kernel_eq_mu2_exists_counterexample_without_key_hyp` | public | PCQ |
| [219](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L219) | `antireflex_units_kernel_eq_mu2` | public | P |
| [248](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L248) | `antireflex_units_kernel_eq_mu2_exists_nontrivial_satisfier` | public | P |
| [256](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L256) | `antireflex_units_kernel_eq_mu2_exists_counterexample_without_key_hyp` | public | PCQ |
| [267](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L267) | `card_mu2_odd_prime_pow` | public | PCQ |
| [369](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L369) | `card_mu2_two` | public | PCQ |
| [371](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L371) | `card_mu2_four` | public | PCQ |
| [373](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L373) | `card_mu2_two_pow_ge_three` | public | PCQ |
| [604](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L604) | `card_mu2_zmod_prime_pow` | public | PCQ |
| [622](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L622) | `card_mu2_odd_prime_pow_exists_nontrivial_satisfier` | public | PCQ |
| [626](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L626) | `card_mu2_odd_prime_pow_exists_counterexample_without_key_hyp` | public | PCQ |
| [629](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L629) | `card_mu2_two_exists_nontrivial_satisfier` | public | PCQ |
| [633](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L633) | `card_mu2_two_exists_counterexample_without_key_hyp` | public | PCQ |
| [636](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L636) | `card_mu2_four_exists_nontrivial_satisfier` | public | PCQ |
| [640](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L640) | `card_mu2_four_exists_counterexample_without_key_hyp` | public | PCQ |
| [643](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L643) | `card_mu2_two_pow_ge_three_exists_nontrivial_satisfier` | public | PCQ |
| [647](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L647) | `card_mu2_two_pow_ge_three_exists_counterexample_without_key_hyp` | public | PCQ |
| [651](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L651) | `card_mu2_zmod_prime_pow_exists_nontrivial_satisfier` | public | PCQ |
| [656](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L656) | `card_mu2_zmod_prime_pow_exists_counterexample_without_key_hyp` | public | PCQ |
| [660](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L660) | `mu2_exists_nontrivial_satisfier` | public | PCQ |
| [664](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L664) | `mu2_counterexample_without_odd` | public | PCQ |
| [669](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L669) | `mu2_member_isUnit` | public | PCQ |
| [675](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L675) | `mu2_member_isUnit_exists_nontrivial_satisfier` | public | PCQ |
| [680](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L680) | `mu2_member_isUnit_exists_counterexample_without_key_hyp` | public | PCQ |
| [699](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L699) | `a1_quotient_invariant_relation` | public | PCQ |
| [786](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L786) | `a1_quotient_invariant_relation_exists_nontrivial_satisfier` | public | PCQ |
| [796](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L796) | `a1_quotient_invariant_relation_exists_counterexample_without_key_hyp` | public | PCQ |
| [805](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L805) | `a1_quotient_disc_lift_obstruction` | public | PCQ |
| [830](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L830) | `a1_exists_nontrivial_satisfier` | public | PCQ |
| [843](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L843) | `a1_quotient_disc_lift_obstruction_exists_counterexample_without_key_hyp` | public | PCQ |
| [865](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L865) | `a1_counterexample_without_singularity` | public | PCQ |
| [880](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L880) | `level7_plucker_span_exclusion_exists_nontrivial_satisfier` | public | PCQ |
| [885](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L885) | `level7_plucker_span_exclusion_exists_counterexample_without_key_hyp` | public | PCQ |
| [890](../lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean#L890) | `a1_quotient_disc_lift_obstruction_exists_nontrivial_satisfier` | public | PCQ |

## Delivery validation

The atomic publisher validated and created exactly one inbox entry. Both delivered files had zero matches in the requested case-insensitive privacy scan. The command `uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited **0**. All nine attack checks, the arithmetic framework and the B13 SymPy certificate passed. The validator counted 19 pages, 41 catalog rows, zero broken links, 50 ledger/archive pairs and one pending entry. [Inbox submission protocol](../../wiki/PROTOCOL.md#L17-L38)
