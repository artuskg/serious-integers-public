# Gate B audit 3 for Wave 4L-e

**All four pinned files pass compilation, kernel replay and the axiom audit. W4L-e4 passes as seven direct archive results at their stated scope. W4L-e1 through e3 qualify as helpers.** The main corrections concern Smith labels, two false packet formulas in the dispatch, the geometric interpretation of the Kummer counts, and a toric counterexample that drops two hypotheses. The nine-tower theorem reaches the raw constant used by the archive.

| Carbon candidate at `e7dafe258e31deac084194a845de55c478708dee` | Named theorems, public + private | Kernel | Mathematical verdict |
| --- | ---: | --- | --- |
| W4L-e1 · B73–B75 | 27 + 1 | PASS | QUALIFY · The determinant, separator quotient and ramified-5 results hold. The generic record admits incorrect Smith labels. The trace theorem proves congruence compatibility. |
| W4L-e2 · B82–B84 | 25 + 1 | PASS | QUALIFY · Genuine prime mass, at least two proper local factors and three actual local shifts. The multiplicity bound needs monomial packet orders. The reciprocity obstruction assumes trivial evaluation on the divisor. |
| W4L-e3 · B92, B90, B81, B57 | 43 + 7 | PASS | QUALIFY · All four counts are cardinalities of actual finite subsets. The PMCD tie and unbounded integer family hold. The topological identification needs the geometric argument. The divisibility falsifier also omits adjointness. |
| W4L-e4 · archive arrows and Fueter–Pólya bounds | 7 + 39 | PASS | PASS · Seven exact signatures. The rational abc and smooth-plane arrows retain their archive premises. The tower bounds are unconditional numerical theorems. |

This is the cross-family kernel and adversarial audit of Carbon’s four files. The helper tags apply to the formal algebra and combinatorics identified below. The e-series prose dispatches are present at the pin. The archive supplies the direct definitions for e4. The repository assigns the wider mathematical and core-wall reviews separately. [Review protocol](../../tools/spec_integrity_checklist.md#L28-L40)

## Reproduction and custody

The compiler inputs were extracted from the pinned Git blobs. For all nine sources, the working files and extracted bytes matched. For each archive import the source also matched the provisioned library’s source copy and SHA-256 receipt. A separate compilation of each archive source reproduced the supplied object byte for byte. W4L-e4 imported all five **supplied** archive objects. The three helper modules import Mathlib alone. The independent archive rebuilds each emitted the one expected placeholder warning.

Lean reported release `4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`, for `arm64-apple-darwin24.6.0`. The Mathlib checkout and dependency lock gave `d13f23b723b8a846827a245b89c10fc7d3f11612`. All 8,908 supplied public package objects matched their successful build receipts, including 8,530 Mathlib objects. Compiler SHA-256 was `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`, checker SHA-256 was `cfde41cb11dde58c84e9c60c551fd104bb2fc1104ad44dca932a923120272a35`, and root Mathlib object SHA-256 was `14aeb8d4c69f45d6d9a29adf04bb5fa23de9a50e1ca7afe3e26316abc69146fe`.

With the pinned binary directory first on `PATH`, `LEAN_PATH` searched the fresh candidate library, the supplied statements library, then the pinned package roots. Each source kept its exact module basename. These were the two commands for each row.

```sh
lean -j2 --json --root="$SRC" -o "$LIB/$MODULE.olean" "$SRC/$MODULE.lean"
leanchecker -v "$MODULE"
```

| Candidate | Lines | Source SHA-256 | Replayed olean SHA-256 | Build / replay seconds | Errors / warnings |
| --- | --- | --- | --- | --- | --- |
| [Wave4_Frey_Companion_And_Separators_Formal](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean) | 678 | `255929f6e5b48850ce31f67716c868feda5f1e09cdaffa24a07b38fcd531f245` | `96fa96acf3e55b15403c8f7f7c3310a34930b1e92c558b10876200af8ab22caa` | 8.6 / 5.51 | 0 / 0 |
| [Wave4_Artin_Selberg_Converse_Formal](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean) | 559 | `f41a710474a045dd0881fbc3b8bd0b099bba54f0eb92f90706dee66fb5e916d9` | `d2a25a8a105ecc3f1be9656044c2c86a41028ca9b8a1399a8b3228a011489ce7` | 8.55 / 5.5 | 0 / 0 |
| [Wave4_Kummer_Quintic_And_PMCD_Repair_Formal](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean) | 1723 | `aa2a17ee72dfa169b1f3d6c18d08201266bb3c57c08635ef8e8c229ff6f5cc6e` | `d4af2532a3ff040599c1773d53be46f8e27787380acf5d8db38765afa5735e98` | 10.22 / 5.09 | 0 / 0 |
| [DirectArrow_SmoothPlane_AbcQ_Fueter9Tower](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean) | 1010 | `4123dfef237da5a17615b6866f859e9c4c24d3f87600ec3c7672801fc5a1116c` | `4dcdbc8430009571c51dc7bd427ca692115771c2722dcbcb28601de5ab53eedf` | 6.63 / 4.78 | 0 / 0 |

Every candidate build and replay exited **0**. Each replay printed its own module name. All eight runs had empty standard error. Compiler JSON contained only the candidates’ 102 informational axiom messages. No flags suppressed candidate diagnostics.

| Imported archive | Source SHA-256 | Supplied and reproduced olean SHA-256 |
| --- | --- | --- |
| [FueterPolyaConjecture](../../statements_only/statements_only/FueterPolyaConjecture.lean) | `6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92` | `e4ac4a2b5040df54b9cb03f3b09af09b074e351c4aa4e8748976ffb804e90192` |
| [EffectiveMordell](../../statements_only/statements_only/EffectiveMordell.lean) | `ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a` | `3fd567810eb1710abc31ec9734dff6057939ab7f708830de21a40ab4c26c4d22` |
| [EffectiveMordellSharp](../../statements_only/statements_only/EffectiveMordellSharp.lean) | `4f9466274fd650396006e1d18a877d755c09e73ea7d721bc511311e0a1590566` | `cbc9e4d195a672772b7ba26429737f9151fd1e2b07e6b8054145de4eb220203a` |
| [AbcInequalityRationals](../../statements_only/statements_only/AbcInequalityRationals.lean) | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` | `d6125c756d093a6c503366be4f3a68024a94689b6e7ffab9159cced9a9dfd3db` |
| [AbcInequalityFields](../../statements_only/statements_only/AbcInequalityFields.lean) | `6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9` | `441e2402654a63c3dd208a3ecff975f0807b58e6848102ff63a230e099348c22` |

## Axioms and transitive dependencies

An isolated Lean driver enumerated the serialized `constNames` of the four modules, looked each name up in the checked environment, and issued `#print axioms` on the kernel name. Independent source enumeration matched every named `theorem` or `lemma` to exactly one stored theorem. This includes the 48 mangled private names. The appendix records the individual results.

| Module | Public | Private | Named | All stored theorem declarations | All stored declarations |
| --- | ---: | ---: | ---: | ---: | ---: |
| e1 | 27 | 1 | 28 | 52 | 78 |
| e2 | 25 | 1 | 26 | 76 | 137 |
| e3 | 43 | 7 | 50 | 284 | 306 |
| e4 | 7 | 39 | 46 | 88 | 91 |
| **Total** | **102** | **48** | **150** | **500** | **612** |

**Zero** candidate declarations introduced an axiom, depended on `sorryAx`, used a custom axiom, or reached an archived lowercase `statement`. Among the 150 named proofs, 3 use no axioms, 18 use only `propext`, 7 use `propext` and `Quot.sound`, and 122 also use `Classical.choice`. Across all 612 stored declarations those same counts are 13, 83, 94 and 422.

The driver checked which of the 41 archive modules were loaded and found exactly the five e4 imports. It walked the type and value constant references from each candidate declaration through the candidate and archive modules. Dependencies below those modules are Lean and its prebuilt packages, which precede the archive. The forbidden set contained all 41 archive endpoints. A deliberately introduced scratch theorem depending on `EffectiveMordell.statement` triggered both the path detector and `sorryAx`.

Positive `#print axioms` controls for `FueterPolyaConjecture.statement`, `EffectiveMordell.statement`, `EffectiveMordellSharp.statement`, `AbcInequalityRationals.statement` and `AbcInequalityFields.statement` **each** returned `propext`, `Classical.choice`, `Quot.sound` and `sorryAx`. Uppercase archive propositions and archive definitions in the exported types are legitimate inputs. [Fueter endpoint](../../statements_only/statements_only/FueterPolyaConjecture.lean#L272-L282) · [Mordell](../../statements_only/statements_only/EffectiveMordell.lean#L106-L121) · [Sharp Mordell](../../statements_only/statements_only/EffectiveMordellSharp.lean#L115-L124) · [Rational abc](../../statements_only/statements_only/AbcInequalityRationals.lean#L40-L49) · [Fields abc](../../statements_only/statements_only/AbcInequalityFields.lean#L76-L87)

## W4L-e1 · Frey pairings and signed separators

**B73.** The exact entries of `J2` give the signed orientation. Both `J2` and `-J2` have square `-I`, transpose equal to their negative and determinant 1. Scratch checked these identities and applied the general pairing identity to a matrix of determinant −1. The five-level and Smith product numerals are exact. The pairing record assumes the cross-products and determinants. A checked counterexample takes `m=4`, `U=V=2I` and assigns both pairs `(1,4)`. It satisfies every record field. For **all** integer matrices `L,R`, the entries of `L(2I)R` are even, so that matrix cannot equal `diag(1,4)`. For Carbon’s actual non-diagonal witness, scratch supplied unimodular row and column operations producing `diag(160,640)` and `diag(576,2304)`. Thus the concrete witness has the advertised Smith forms. A generic Smith claim needs the first determinantal divisor or an equivalent change-of-basis certificate. The association to the five modular curves comes from the lattice computation. [Matrix and record](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L28-L94) · [Concrete witness](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L217-L256) · [Five-level calculation](../../wiki/pages/10-verified-building-blocks.md#L501-L505)

**Restricted determinant.** The mod-5 hypothesis tests both coordinates on both basis columns. Hence all entries of `QB` are divisible by 5 and `25 ∣ det(QB)`. Taking `Q=I, B=5I` gives determinant 25 exactly, with `det Q=1`. Taking `B=0` satisfies the restricted hypothesis for every `Q`, with determinant zero. Conversely `diag(1,25)` has determinant 25 and fails entrywise divisibility. With the whole lattice tested and `QF=368640 I`, the stronger conclusion really does place both fives in `det Q` and exclude 5 from `det F`. The odd-factor theorem cancels 45 entrywise. [Factor extraction and determinant proofs](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L98-L175) · [One-factor counterexample](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L258-L275)

**Trace ideal.** The theorem gives equivalent congruence and divisibility conditions, plus parity and a product identity modulo 8 for odd `p`. The checked composite `p=9, aₚ=10` is admissible. Even restricting to odd primes, the assignment `aₚ=p+1−16` makes every difference exactly 16 and generates `16ℤ`. The congruence alone therefore leaves the claim of exact ideal `8ℤ` open. [Trace theorem](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L177-L215) · [Fixture-level ideal result](../../wiki/pages/10-verified-building-blocks.md#L501-L505)

**B74.** The factorizations of 37,440, 32,766 and 16,383, the named primalities, and `3 ∣ 96 ∣ 288` hold. The general signed-separator theorem constructs a surjection to `ZMod (d₁/d₂)`. Use first projection on `ℤ²`, with `K₂=ℤ²`. Both `K₁=2ℤ×3ℤ` and `K₁=2ℤ×{0}` give image ratio 2. Scratch computed respective subgroup indices 6 and 0, the latter Lean’s value for an infinite quotient. Finiteness gives a positive multiple and equality requires more. For Carbon’s specific `96ℤ ≤ 32ℤ` fixture scratch also proved index **3**. The exported existential only states positive divisibility. Attaching these numbers to the companion curve and its signed Sturm lattices uses the independent curve computation. [Quotient and finite specialization](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L283-L407) · [Witness and reverse containment](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L409-L496) · [Companion identification](../../wiki/pages/10-verified-building-blocks.md#L507-L511)

**B75.** The pair representation uses the explicit golden-ring multiplication. Norm multiplicativity, conjugation, the square and norm of `(-1,2)`, and the two divisibility equivalences hold for all input pairs. Scratch checked `4N(a,b)=(2a+b)²−5b²`. For `(2,1)` the norm is 5, while for `(5,5)` it is 25. The unit `(0,1)` has norm −1. Conjugate membership in the ramified ideal follows from membership of the original pair. The second factor of 5 occurs exactly when both coordinates are divisible by 5. Applying this arithmetic to a Ribet eigenvalue requires identifying the eigenvalue with its coefficient pair. [Operations and ramification](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L501-L621) · [Boundary witnesses](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L622-L648)

## W4L-e2 · prime weights, packets and twists

**B82 prime mass.** With `T ⊆ S`, positive test mass forces a genuine prime in `T`. The actual discrepancy sum ranges only over `S`, whose members are prime. A scratch structure with `S={2}`, `w(2)=1` and `w(n)=v` for all other indices is valid for **every real** `v`. Its values at 0 and 4 can be negative, and the tested discrepancy for constant coefficients 3 and 1 still equals 2. Thus the composite-cancellation loophole is closed for this sum. A global-support claim about the function `w` would require an extra restriction. Total mass one already implies nonemptiness. The lower-bound argument itself uses nonnegativity on the tested set and a positive mass on `T`. The coefficients are arbitrary real functions. [Weight, support and bound](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L32-L77) · [Shipped controls](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L212-L248)

**Euler presentation.** The product is a polynomial over `ℂ` with at least two factors, each of degree at least two and constant coefficient one. The degree constraint rules out zero, unit and single-factor escapes. Scratch proved the degree-four bound even after removing constant-term normalization and verified a reducible cubic `(X+1)(X²+1)` has no such presentation. The extremal example repeats the same quadratic twice. Distinctness, irreducibility and an analytic global Euler product would all be extra conditions. [Formal presentation](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L79-L120) · [Repeated quadratic](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L258-L278)

**Packet correction.** The dispatch mixes its permutation packets and induced monomial packets in two identities. On `Ξ=(0,−1,1,0,1)` the dispatched second permutation identity reads `2=3`. Removing the surplus `o₄` on the right, or adding `o₄` to the left, gives the exported identities. On `Θ=(0,−1,1,1,0)` the dispatched multiplicity identity reads `0=3`. The valid right-hand side is `o₀+3 monP+4 monQ+o₄`. The distinction changes the inequality too. The vector `(0,−1,0,0,0)` satisfies the dispatch’s permutation sign hypotheses at `k=1` and has `ordZetaL=−3`. The source proves the monomial bound, with equality 4 at `Θ`. The vector `Ξ` gives 5 and the χ₄ witness gives 3. `NonTrivialPacketFactor` also admits `(0,0,0,1,0)`, an active packet with all orders nonnegative. A pole of positive order is a separate input. [Dispatch formulas](web_ui_prompts/prompt_w4L_e2_56pro_artin_selberg_converse_formal_lean.md#L23-L33) · [Two packet systems and corrected identities](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L123-L205) · [Independent multiplicity argument](../wave-04/webui_audit_w4_03_04_carbon.md#L141-L153)

**B83.** Primality and the modular identities for 41,959 are exact. The local twist parameter is the concrete `ZMod 3`, with three elements and two nonzero ones. Each shift of the spectrum `(0,1,2)` fixes one eigenline, giving exponent 2. The extension to any bijective spectrum is substantive. The repeated spectrum `(0,1,1)` starts with one fixed line and conductor 2, then gives conductors **3 and 1** at shifts 1 and 2. This identifies the missing hypothesis in a generalization from untwisted fixed dimension alone. The source supplies the local shifts directly. Actual global primitive twists, conductor realization at that prime and their analytic properties require additional arithmetic. [Prime and tame shifts](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L306-L389)

**B84.** For any labels in any type and values in any commutative group, evaluating the formal divisor at `p−q` gives `ψ(p)ψ(q)⁻¹`. Scratch proved that trivial evaluation is **equivalent** to `ψ(p)=ψ(q)`. A constant assignment satisfies it for every pair. The positive complex root witness in the source uses exactly such an assignment on natural numbers. With different labels assigned 1 and a nontrivial fifth root, the flip orders coexist and the principal-evaluation premise fails. This checks the impossibility theorem on both sides. Primality of 419, 443 and 2 alone supplies no principal ideal or Frobenius class. The actual principal-ideal certificates belong to the number-field argument. [Divisor and obstruction](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L392-L470) · [Constant witness](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L476-L531) · [Arithmetic certificates](../wave-04/webui_audit_w4_03_04_carbon.md#L156-L176)

## W4L-e3 · Kummer deletion counts, smooth partners, pruning and growth

**B92.** The underlying type reduces to `Fin 4 → ZMod 2`. The kept family is `univ.powerset.erase univ`. It contains the empty kept set and excludes the full kept set. Goodness is closure under `x+y+z`, and the file proves its equivalence to an empty set or a translate of a linear submodule. Nonzero linear functionals and both offsets produce 30 distinct hyperplanes of size 8. Distinct ordered triples generate 4-point planes in fibers of size 24, giving 140 such planes. The 8-point classification uses 40,320 frames and the lower bound of 1,344 frames per good 8-set. [Kept type and affine criterion](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L34-L136) · [Hyperplanes and triples](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L214-L313) · [Plane fibers](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L475-L562) · [Eight-point classification](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L619-L795)

| Predicate on the 65,535 nonempty deletions, with kept set `K=Dᶜ` | Kernel result | Independent enumeration |
| --- | ---: | ---: |
| `K` is ternary-closed, including the empty set | 307 | 307 |
| `K` fails ternary closure | 65,228 | 65,228 |
| `K` is nonempty and lies in no affine hyperplane | 60,228 | 60,228 |
| `9 ≤ K.card`, equivalent here to deleting 1–7 points | 26,332 | 26,332 |

Scratch proved the complement map transports **arbitrary filtered cardinalities** between the two powersets and instantiated it on all four predicates. Every displayed count therefore also holds on `((univ : Finset (Fin 4 → ZMod 2)).powerset.erase ∅)` itself. An independent Python loop represented all sixteen four-coordinate vectors by bits and visited every proper kept mask once. It tested ternary XOR closure, computed the affine hull by spanning differences from one chosen point, and tested containment against the masks of all nonzero dot products and both offsets. Every mask agreed under the applicable criteria. Good slice counts by size 0, 1, 2, 4 and 8 were **1, 16, 120, 140, 30**. The hull-size census at 0, 1, 2, 4, 8 and 16 was **1, 16, 120, 700, 4,470, 60,228**. The source’s 60,228 proof partitions actual sets by their unique hull, including 5 spanning subsets per 4-plane and 149 per hyperplane. [Powerset counts](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L797-L950) · [Hull fibers](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1069-L1188) · [Final fiber sum](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1289-L1353)

A 5-point affine frame `{0,e₀,e₁,e₂,e₃}` already spans the whole space and fails ternary closure. An actual 8-point hyperplane spans only itself. The zero normal gives all 16 points or the empty set, explaining why the parameter set excludes it. Coincident generators can yield only two points in the triple-plane construction. Every 9-point kept set escapes every hyperplane by cardinality alone. For the frame helper, either all sixteen points belong to the ambient set or its cardinality is 16, and scratch proved the equivalence. The nonempty hypothesis can also be removed from the hull-versus-hyperplanes equivalence, since the empty hull is empty and sits in a hyperplane. [Frame definitions](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L297-L353) · [Small deletions and hull](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L909-L1031)

For each **nonempty** `K`, scratch produced `d ≤ 4` with `(affHull K).card=2^d` and proved `kummerSingCount K.card d = 0 ↔ IsGoodKummerKeptSet K`. The numeric criterion works even at `k=0` on its stated upper range, but the good empty kept set is its own geometric case and the raw count there is 16. At `(k,d)=(3,1)` and `(16,5)`, natural subtraction saturates and gives zero despite `k≠2^d`. The Lean types count finite predicates. Identifying them with smooth universal orbifold covers and simply connected complements uses the Kummer uniformization and van Kampen argument. Its special case for deleting all sixteen curves is essential. [Singular-count definition and fixtures](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1354-L1466) · [Geometric identification](../wave-04/webui_audit_w4_07_carbon.md#L123-L136)

**B90.** Both the base point and its distinct zero-distance partner are quantified inside `U`. On `Fin 2` with `U={0}` and zero distance, the old predicate holds and the repaired one fails. The punctured ℂ² example in the source supplies an inhabited positive fixture. Scratch proved that every singleton fails for every distance and that the empty locus passes for every distance. On the two-point full locus the predicate even accepts a function with diagonal −1 and off-diagonal zero. A geometric application must therefore supply both the actual smooth locus and its Kobayashi pseudodistance. [Two predicates and witnesses](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1471-L1544)

**B81.** The pruning definitions require an attainable minimum and a lower bound on every feasible retention. At `t=3`, both `(4,1)` and `(3,2)` attain 5, including their five-bin zero paddings. The capacity pairs differ as multisets. The first has the sole minimizer `(2,1)`. The second also admits `(1,2)`. A one-bin capacity gives 9, and choosing one entry from each of three occupied bins can give 3. Scratch checked uniqueness of the *value*, an impossible retention with insufficient capacity, and the three-bin countermodel `(2,2,1,0,0)` to a universal value of 5. Independently enumerating all 126 labelled five-bin histograms of mass five gave 5 minima of value 9, 40 of value 5 and 81 of value 3. The candidate proves the two-bin family and the two five-bin ties. [Pruning definitions and theorems](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1549-L1628)

**B57.** For each threshold `M`, the construction takes `m=2(M+3)`, `u=4(M+3)`, `(c,g,k,q)=(8,4,2,1)`, and a prime `p>2m`. Both adjointness equations and the exact quotient hold. Scratch instantiated it at one million. The companion `no_fixed_tuple_satisfies_unbounded_growth` follows already by substituting `M=m`, for any additional predicate. The mathematical content is the constructed unbounded family of integer solutions. Geometrically realizing them as toric data on modular curves, or realizing the auxiliary prime as a place of such a curve, is additional work. [Family and quantifier order](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1631-L1663) · [Original geometric parameters](../../wiki/pages/10-verified-building-blocks.md#L399-L403)

**The divisibility falsifier also drops the first adjointness equation.** Its tuple `(m,c,u,g,k,q)=(1,8,1,4,2,1)` loses both `g ∣ u` and `k²u=mc`, since `4≠8`. In scratch, assuming only `g,k>0`, `k²u=mc` and `kg=c`, cancellation gives `ku=mg`, then `mg²=cu` and `m=cu/g²`. Thus dropping divisibility alone cannot falsify this formula. The tuple `(1,4,1,2,2,1)` retains both equations, fails `2 ∣ 1` and still gives `m=1`. This correction leaves the positive unbounded-family theorem valid. [Exact falsifier signature](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1666-L1677)

## W4L-e4 · exact archive types

A separate Lean module ascribed independently constructed types to all seven exports. It used definitional equalities to unfold the whole bounded-degree abc clause, both sharp abc clauses, the smooth and affine Mordell predicates, the two height functions, and the occurrence of the Fueter constant in `RationalCase`. A second driver inspected the unexpanded kernel types and required the archive declaration names in each row. This checks the identity of the raw symbols even when two definitions reduce to the same expression.

| Export | What the kernel checked |
| --- | --- |
| `abcRationals_implies_abcFields_at_Q` | `AbcInequalityRationals.Statement` implies exactly the `F=ℚ` slice of `InequalityFixedDegree`, for all `t` and `x≠0,1`. The proof uses a positive coprime natural triple, the rational height, equality of the ideal and natural log radicals, and domination of the two tower constants. The remaining number fields are outside the conclusion. [Export](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L724-L802) · [Fields clause](../../statements_only/statements_only/AbcInequalityFields.lean#L72-L85) |
| `mordellSharp_smoothPlane_const_domination` | Unconditional RHS comparison for a homogeneous ternary polynomial of degree `N≥4`, `d≥1`, bounded coefficient heights, and the actual `hP G`. The support-cardinality bound absorbs its height sum into the affine bound. Homogeneity alone supplies the polynomial hypothesis, with `d` an independent positive integer. [Export](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L807-L869) · [Sharp RHS](../../statements_only/statements_only/EffectiveMordellSharp.lean#L79-L83) · [Affine RHS](../../statements_only/statements_only/EffectiveMordell.lean#L47-L52) |
| `mordellSharp_smoothPlane_implies_effectiveMordell_bound` | The premise is archive `SmoothPlane`. The domain uses archive `Smooth N G` and the conclusion uses `EffectiveMordell.AbcStatement.absoluteLogHeight (P j / P i)`. The two archived heights are definitionally equal. This gives the affine RHS constants for a smooth projective-coordinate bound. Deriving the complete bivariate `Plane` predicate would require its model and genus hypotheses. [Export](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L875-L889) · [Smoothness and height](../../statements_only/statements_only/EffectiveMordellSharp.lean#L14-L24) · [Affine predicate](../../statements_only/statements_only/EffectiveMordell.lean#L44-L52) |
| `abcFields_fixedDegree_implies_allDegrees_at_d` | Both sides use the same archive `SharpInequalityAt d (1/(n+1))`. Only the additive constant grows. The export assumes `1≤d` and the fixed clause at that `d,n`. Scratch also derived the full conditional `SharpInequalityFixedDegree → SharpInequalityAllDegrees`, since a number field has positive rational finrank and the degree-zero clause is empty. [Export](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L893-L916) · [Both archive constants](../../statements_only/statements_only/AbcInequalityFields.lean#L45-L68) |
| `fueterPolya_constantZero_ge_tower6` | Strict `tower 6 (1000*k^8+4) < BoundConstants.constantZero k` for each `k≥1`. Scratch proved the raw constant at zero is zero, so the positive-`k` qualification matters. [Export](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L920-L967) · [Raw constant](../../statements_only/statements_only/FueterPolyaConjecture.lean#L65-L83) |
| `fueterPolya_termsConst_gt_tower6` | Strict `tower 6 1004 < termsConst`, unconditionally, for the exact rational-case constant. [Export](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L969-L980) · [Raw definition](../../statements_only/statements_only/FueterPolyaConjecture.lean#L255-L277) |
| `fueterPolya_termsConst_gt_tower9` | Strict `tower 9 4 < termsConst`. The proof finds a subexpression `constantZero K` with `tower 3 4 ≤ K` and composes the archive tower heights. This is a lower bound. An upper bound or an optimal tower height would require a further theorem. [Subexpression proof](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L674-L713) · [Export](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L982-L1000) |

**Namespace correction.** The raw constant in both tower conclusions is `FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst`. The brief’s `FueterPolyaConjecture.Arithmetic.FueterPolya.termsConst` has no declaration in the pinned environment. The archive defines the real constant as `sumOfTwoBounds subspaceConstant` and inserts that very term as the argument of `RationalStatement`. The scratch checks cover all three links. [Archive declaration and consumer](../../statements_only/statements_only/FueterPolyaConjecture.lean#L255-L280)

**Inhabited domains.** Scratch admitted rational abc inputs on all three intervals cut out by 0 and 1, as well as the coprime triple `2+3=5`. For Mordell it proved archive smoothness over the algebraic closure for `16X₀⁴+X₁⁴−X₂⁴` over `ℚ`, verified its rational point `(1,0,2)`, found a common coefficient-height bound and checked the selected ratio has positive absolute log height `log 2`. The homogeneous quartic `X₀⁴` fails the same smoothness predicate. These are tests of the quantified inputs. The rational abc and sharp Mordell assumptions remain explicit. [Exact abc and Mordell premises](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L724-L734) · [Mordell specialization](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L875-L889)

## Wiki validation

The prescribed privacy scan returned zero matches in both deliverables. Exactly one *inbox entry* *(private archive)* was submitted through the wiki tool. The following command exited 0.

```sh
uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math
```

## Adversarial coverage and individual axiom results

There is one scratch sample for **each of the 104 helper theorems**, matched by module and source line. Samples specialize open statements or extract the relevant consequence of a closed witness. They include all nine private helper theorems in e1–e3 and cover all four custom structures. Separate scratch proofs supply the counterexamples, reduced hypotheses and archive type checks described above. A structural scan also examined all 104 helper signatures and their 77 leading propositional binders for immediate premise reuse and literal proof-argument erasure. A synthetic implication with a redundant premise triggered both controls. The mathematical redundancy findings above have separate proofs.

The 104 samples, seven type ascriptions and 80 other named scratch proofs yielded **191 clean** supplementary axiom reports. All twelve scratch verification modules passed kernel replay. The independent enumeration and the direct Lean powerset transport provide different checks on B92. A reproducibility index and hashes follow. The script and driver names refer to the designated scratch project.

| Check | Scratch file | SHA-256 |
| --- | --- | --- |
| Source and build verifier | `audit.py` | `8ca30b8c02e0db6b34286be711eade3933194b054240fd1d3e3791c91bad9f51` |
| Checked-environment inventory and five positive controls | `src/AuditAxioms.lean` | `75a4fbf39d2465db60dab65fa48b155911d8370c4477dd3ff7c8997a2ae86d71` |
| Independent seven types and archive equalities | `src/ExactTypes.lean` | `6e60dacbff88cda803331323b3e93ccad39c93d165381cef99e59b8b71a6a208` |
| Archive symbols in the unexpanded theorem types | `src/ArchiveHeads.lean` | `342b00715b5f32b1dcb5f007d48ef39f85625cfeaa34fdeebff0f90d8d83b6c1` |
| Frey counterexamples and separator indices | `src/FreyProbes.lean` | `1b7588869e5fd06f6bdfb472facd3313fad6c15f488f126a0cdb296c3a5622d0` |
| Artin packet, support and twist counterexamples | `src/ArtinProbes.lean` | `c2ea12c2a684fe6974e60ee3eaff6ed69b2710d93135ae4d9e264c75e1036206` |
| Kummer, smooth locus, pruning and toric counterexamples | `src/GeometryProbes.lean` | `5fc88b434959a4cb6407bfc77aab8831b28356ab7270217036c6227e6158a8fe` |
| Powerset complement transport and arbitrary hull dimension | `src/CountCoverage.lean` | `4df9fb2fb28c94a7dcf4f54c872cdf01ad619b447526babdb11a621da3e50c7b` |
| Smith fixture, exact index, finite-set and pruning refinements | `src/Sharper.lean` | `d7300683a1345b418b86216231ddc941b85f22601eed7eacdb71f6f7b7a882f7` |
| Archive domain and growth boundary witnesses | `src/DirectProbes.lean` | `6938678104d93ab9811d429eaa3f7c360f4f53375b7b6b0b4398a3bad4231a68` |
| Exhaustive leading-premise scan with a positive control | `src/Weakenings.lean` | `e4a90ec5d5b0c1b3f83a47d6894a6dc64da46a0a8887fd4f1728cd853467ce64` |
| Named samples for e1 | `src/Samples1.lean` | `eae3d80c453b642bcad6d98bb94f25d18467873d348847b222110d17a4465e57` |
| Named samples for e2 | `src/Samples2.lean` | `0e5c3cd987392b51cf948f3a4687b57f21e1043b1797bd200ccc592bc93cc87c` |
| Named samples for e3 | `src/Samples3.lean` | `13353507a44df313ea0f850c5b7b1494faeef9e27b118e65136549dd6289c4d0` |
| Axiom check on 191 supplementary proofs | `src/CheckedProbes.lean` | `b836fc2e60817f84f3d64e7730fd2b5cc5ca4961c23c113345fe84f5b900652d` |
| Independent exhaustive four-coordinate enumeration | `enumerate_kummer.py` | `f81cf94ee4be4f6866d513eca0fffb72bbf0c97846d29e87f3300fadda451b80` |
| Independent five-bin capacity enumeration | `pmcd.py` | `b4ec5993b9866211bd6b71385ecd7d3b616e64ebbca27d518b53927078618658` |

The table below records every author-named theorem. `P` denotes `propext`, `Q` denotes `Quot.sound`, and `C` denotes `Classical.choice`. A dash means the proof is axiom-free. Source links identify the exact theorem. In e1–e3 the sample name is `TestsN.testLk`, where `N` is the module number and `k` is the linked line number.

### W4L-e1 · 28 named proofs

| Theorem | Line | Visibility | Axioms |
| --- | --- | --- | --- |
| [J2_mul_self](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L31) | 31 | public | PQC |
| [J2_sq](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L35) | 35 | public | PQC |
| [J2_transpose](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L38) | 38 | public | PQC |
| [J2_det](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L42) | 42 | public | PQC |
| [transpose_mul_J2_mul_self](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L46) | 46 | public | PQC |
| [SymplecticPairingData.smith_product_eq_sq](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L74) | 74 | public | PQC |
| [b73_five_level_pairings_and_odd_splits](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L85) | 85 | public | PQC |
| [b73_matrix_odd_factorization](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L101) | 101 | public | PQC |
| [b73_smith_invariant_identities](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L120) | 120 | public | P |
| [b73_mod5_sublattice_det_div25](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L133) | 133 | public | PQC |
| [b73_mod5_rank_zero_forces_both_old_fives](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L160) | 160 | public | PQC |
| [b73_eisenstein_trace_ideal_mod8](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L180) | 180 | public | PQC |
| [b73_exists_nontrivial_satisfier](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L220) | 220 | public | PQC |
| [b73_exists_counterexample_without_divisibility](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L260) | 260 | public | PQC |
| [b74_companion_32766j1_factorizations](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L283) | 283 | public | PQC |
| [b74_signed_separator_identities](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L297) | 297 | public | P |
| [b74_general_signed_separator_index_dvd](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L313) | 313 | public | PQC |
| [b74_finite_signed_separator_pos_index](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L399) | 399 | public | PQC |
| [b74_exists_nontrivial_satisfier](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L412) | 412 | public | PQC |
| [b74_exists_counterexample_without_containment](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L480) | 480 | public | PQ |
| [zphiNorm_mul](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L524) | 524 | public | PQ |
| [zphi_mul_conj](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L530) | 530 | public | P |
| [zphiSqrt5_properties](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L535) | 535 | public | P |
| [int_five_dvd_of_dvd_sq](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L541) | 541 | private | PQC |
| [b75_ramified5_ideal_iff](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L548) | 548 | public | PQC |
| [b75_ramified5_vs_rational5_dichotomy](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L589) | 589 | public | PQC |
| [b75_exists_nontrivial_satisfier](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L624) | 624 | public | P |
| [b75_exists_counterexample_without_norm_div5](../lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean#L638) | 638 | public | PQC |

### W4L-e2 · 26 named proofs

| Theorem | Line | Visibility | Axioms |
| --- | --- | --- | --- |
| [NontrivialPrimeWeight.exists_prime_pos_weight](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L44) | 44 | public | PQC |
| [weighted_euler_discrepancy_lower_bound](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L60) | 60 | public | PQC |
| [finset_prod_ne_zero_of_coeff_zero_one](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L90) | 90 | private | PQC |
| [proper_euler_presentation_degree_ge_four](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L104) | 104 | public | PQC |
| [degree_three_no_proper_euler_presentation](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L115) | 115 | public | PQC |
| [ordZetaL_expand](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L153) | 153 | public | PQC |
| [brauer_hecke_pole_transfer](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L161) | 161 | public | P |
| [erh_multiplicity_four_identity](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L172) | 172 | public | PQC |
| [erh_multiplicity_four_lower_bound](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L180) | 180 | public | PQC |
| [theta_xi_and_chi4_sharpness_evaluations](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L195) | 195 | public | PQC |
| [b82_exists_nontrivial_satisfier](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L212) | 212 | public | PQC |
| [b82_exists_counterexample_without_prime_mass](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L283) | 283 | public | PQC |
| [b83_prime_41959_invariants](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L307) | 307 | public | PQC |
| [b83_tame_cubic_twist_conductor_exp_eq_two](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L338) | 338 | public | PQC |
| [b83_bijective_inertia_twist_conductor_exp_eq_two](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L346) | 346 | public | PQC |
| [b83_exists_nontrivial_satisfier](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L366) | 366 | public | PQC |
| [b83_exists_counterexample_for_trivial_inertia](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L380) | 380 | public | PQC |
| [twoPrimeDivisor_valuations](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L397) | 397 | public | PQC |
| [evalDivisor_twoPrimeDivisor](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L417) | 417 | public | PQC |
| [modulus_one_principal_ideal_eq](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L425) | 425 | public | PQC |
| [order5_order3_incompatible_monoid](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L433) | 433 | public | — |
| [order5_order3_incompatible_complex](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L448) | 448 | public | PQC |
| [b84_grh_free_principal_ideal_reciprocity_obstruction](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L456) | 456 | public | PQC |
| [b84_fable_theta_xi_prime_witnesses](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L469) | 469 | public | PQC |
| [b84_exists_nontrivial_satisfier](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L476) | 476 | public | PQC |
| [b84_exists_counterexample_when_trivial](../lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean#L529) | 529 | public | PQC |

### W4L-e3 · 50 named proofs

| Theorem | Line | Visibility | Axioms |
| --- | --- | --- | --- |
| [f2_4_card](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L38) | 38 | public | PQC |
| [f2_4_univ_card](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L41) | 41 | public | PQC |
| [card_filter_add_not](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L44) | 44 | private | PQC |
| [f2_4_nonzero_card](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L56) | 56 | public | PQC |
| [zmod2_zero_or_one](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L59) | 59 | public | PQC |
| [zmod2_add_self](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L64) | 64 | public | PQC |
| [f2_4_add_self](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L67) | 67 | public | PQC |
| [f2_4_neg_eq_self](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L71) | 71 | public | PQC |
| [f2_4_sub_eq_add](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L75) | 75 | public | PQC |
| [isGoodKummerKeptSet_iff_empty_or_affineSubspace](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L91) | 91 | public | PQC |
| [goodKummerKeptSet_card_cases](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L136) | 136 | public | PQC |
| [isGoodKummerKeptSet_of_card_le_two](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L186) | 186 | public | PQC |
| [dotF2_add_right](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L216) | 216 | public | PQC |
| [dotF2_zero_right](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L219) | 219 | public | PQC |
| [hyperplane_isGood](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L231) | 231 | public | PQC |
| [hyperplane_card_eq_eight](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L237) | 237 | public | PQC |
| [hyperplane_param_injective](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L241) | 241 | public | PQC |
| [affHyperplanes_card_eq_30](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L284) | 284 | public | PQC |
| [mem_orderedTriplesIn](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L300) | 300 | public | PQC |
| [orderedTriplesIn_card](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L312) | 312 | public | PQC |
| [planeOfTriple_card_and_good](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L350) | 350 | private | PQC |
| [affPlanes2In_classification_and_card](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L478) | 478 | public | PQC |
| [affPlanes2_univ_card_eq_140](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L554) | 554 | public | PQC |
| [extendGood_props](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L567) | 567 | private | PQC |
| [orderedHypFramesIn_card](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L623) | 623 | private | PQC |
| [hypOfFrame_eq_of_mem](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L647) | 647 | private | PQC |
| [good8_mem_image_and_fiber](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L690) | 690 | private | PQC |
| [goodSets8_eq_affHyperplanes](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L759) | 759 | public | PQC |
| [b92_kummer_65535_good_vs_bad_classification](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L804) | 804 | public | PQC |
| [b92_kummer_26332_small_deletions_simply_connected](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L909) | 909 | public | PQC |
| [subset_affHull](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L957) | 957 | public | PQC |
| [affHull_isGood](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L963) | 963 | public | PQC |
| [affHull_minimal](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L969) | 969 | public | PQC |
| [affHull_eq_self_of_isGood](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L975) | 975 | public | PQC |
| [proper_good_subset_some_hyperplane](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L981) | 981 | public | PQC |
| [affHull_eq_univ_iff_not_subset_hyperplanes](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1019) | 1019 | public | PQC |
| [goodKeptSlice_cards_and_mem](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1037) | 1037 | private | PQC |
| [b92_kummer_60228_simply_connected_total](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1069) | 1069 | public | PQC |
| [b92_kummerSingCount_zero_iff](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1361) | 1361 | public | PQ |
| [kummer_exists_nontrivial_satisfier](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1394) | 1394 | public | PQC |
| [kummer_exists_counterexample_bad_orbifold](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1421) | 1421 | public | PQC |
| [smoothLocusZeroDist_implies_leaky](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1478) | 1478 | public | PQC |
| [leaky_does_not_imply_smoothLocusZeroDist](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1486) | 1486 | public | PQC |
| [smoothLocusZeroDist_exists_nontrivial_satisfier](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1506) | 1506 | public | PQC |
| [pmcd_all_positive_two_bin_mass5_min5](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1561) | 1561 | public | PQ |
| [pmcd_capacity_pruned_min_tie](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1577) | 1577 | public | PQC |
| [pmcd_exists_counterexample_without_two_positive_bins](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1614) | 1614 | public | PQ |
| [toric_unbounded_degree_family](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1632) | 1632 | public | PQC |
| [no_fixed_tuple_satisfies_unbounded_growth](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1657) | 1657 | public | P |
| [toric_exists_counterexample_without_divisibility](../lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean#L1671) | 1671 | public | P |

### W4L-e4 · 46 named proofs

| Theorem | Line | Visibility | Axioms |
| --- | --- | --- | --- |
| [self_lt_two_pow](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L41) | 41 | private | P |
| [self_le_two_pow](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L44) | 44 | private | P |
| [tower_eq](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L47) | 47 | private | P |
| [tower_pos](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L57) | 57 | private | P |
| [tower_succ_pos](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L65) | 65 | private | P |
| [tower_mono_right](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L69) | 69 | private | P |
| [tower_add](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L79) | 79 | private | P |
| [rat_log_discr](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L96) | 96 | private | PQC |
| [rat_integral_cast](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L102) | 102 | private | PQC |
| [rat_integer_finrank](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L106) | 106 | private | PQC |
| [rat_absNorm_span_nat](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L114) | 114 | private | PQC |
| [prime_ringOfIntegers_of_natPrime](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L122) | 122 | private | PQC |
| [ratSpectrumOfPrime_absNorm](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L156) | 156 | private | PQC |
| [spectrum_ext](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L160) | 160 | private | PQC |
| [rat_spectrum_data](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L167) | 167 | private | PQC |
| [rat_valuation_int_eq_one_iff](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L240) | 240 | private | PQC |
| [rat_valuation_reduced_div_ne_one_iff](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L248) | 248 | private | PQC |
| [exists_coprime_triple_of_rat](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L284) | 284 | private | PQC |
| [rat_logarithmicRadical_eq](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L333) | 333 | private | PQC |
| [log_two_le_one](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L424) | 424 | private | PQC |
| [abcQ_tower_arg_le](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L428) | 428 | private | PQ |
| [discr_log_nonneg](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L437) | 437 | private | PQC |
| [absoluteLogHeight_nonneg](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L442) | 442 | private | PQC |
| [homogeneous_fin3_support_card_le](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L448) | 448 | private | PQC |
| [smoothPlane_exp_dom_1](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L469) | 469 | private | PQC |
| [smoothPlane_exp_dom_2](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L473) | 473 | private | PQC |
| [two_pow_le_comparisonConstantDiagonal](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L479) | 479 | private | PQC |
| [aux_tower_lt](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L529) | 529 | private | PQC |
| [blockSize_pos](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L535) | 535 | private | PQ |
| [le_blockSize](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L545) | 545 | private | PQC |
| [two_pow_two_pow_le_pow_four_pow](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L555) | 555 | private | P |
| [tower3_four_le_kappa22](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L563) | 563 | private | PQC |
| [step_lt_kappa31](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L610) | 610 | private | — |
| [step_le_kappa29](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L615) | 615 | private | P |
| [step_le_kappa30](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L622) | 622 | private | P |
| [step_le_kappa37](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L628) | 628 | private | PQC |
| [step_le_kappa39](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L650) | 650 | private | PQC |
| [step_le_sumOfTwoBounds_kappa40](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L666) | 666 | private | — |
| [constantZero_lt_termsConst](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L674) | 674 | private | PQC |
| [abcRationals_implies_abcFields_at_Q](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L724) | 724 | public | PQC |
| [mordellSharp_smoothPlane_const_domination](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L807) | 807 | public | PQC |
| [mordellSharp_smoothPlane_implies_effectiveMordell_bound](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L875) | 875 | public | PQC |
| [abcFields_fixedDegree_implies_allDegrees_at_d](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L893) | 893 | public | PQC |
| [fueterPolya_constantZero_ge_tower6](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L920) | 920 | public | PQC |
| [fueterPolya_termsConst_gt_tower6](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L971) | 971 | public | PQC |
| [fueterPolya_termsConst_gt_tower9](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L984) | 984 | public | PQC |
