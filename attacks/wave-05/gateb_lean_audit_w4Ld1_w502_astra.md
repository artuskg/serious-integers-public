# Cross-family Gate-B Lean audit 4

**W4L-d1 passes all four locked numerical theorems. W5-02 passes the locked conditional fixed-slope abc theorem.** All five qualify for `[lean-direct]` at commit `abe9107497454474341bf11f26d45a84f6376685`. The audit brief contains one incorrect W5 namespace. The independent check against that literal spelling failed as expected. The archive, the dispatch lock and the compiled theorem agree on `AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt`. [Specification protocol](../../tools/spec_integrity_checklist.md#L26-L40) · [W4 lock](../wave-04L/web_ui_prompts/prompt_w4L_d1_56pro_constant_spine_vojta_lean.md#L15-L36) · [W5 lock](web_ui_prompts/prompt_w5_02_turn2_offline_lean.md#L22-L29) · [Archive definition](../../statements_only/statements_only/AbcInequalityRelative.lean#L40-L49)

| Target | Gate B | What the tag covers |
| --- | --- | --- |
| W4L-d1 | **PASS** | `constantZero 0 = 0`, the strict height-six sandwich for every positive input, the numerical Vojta comparison at relative parameters `(1,0)`, and the unconditional Ackermann conjunct of `ExplicitWith vojtaConst`. |
| W5-02 | **PASS** | From the exact `EffectiveMordellSharp.Statement`, a uniform pointwise inequality over every archive number field with fixed parameters `(3^(2^420), 3^(2^420), 3^(2^420), 2^55)`. Only the Siegel conjunct is needed. |
| Literal `AbcInequalityRelative.AbcStatement.AllFieldsAt` in the audit request | **FAIL** for that identifier | Lean reports `Unknown identifier`. The `AbcStatement` namespace supplies the height and radical. The predicate lives in `Arithmetic.ConstantSlope`. |

## Frozen inputs, compilation and replay

Each source matched the SHA-256 below before compilation and after the mathematical probes. A byte comparison also matched the working file, the Git blob at the pin and the exact source copy compiled by the toolkit. I rebuilt the four archive objects in a fresh directory under `/tmp/`. All four outputs matched their supplied objects byte for byte. The package search path contained only the toolkit's eight official package roots, the four fresh archive objects and the current candidate output. *Toolkit compile path* *(private archive)* · *Archive build path* *(private archive)*

| Candidate | Lines | Source SHA-256 before and after | Replayed object SHA-256 |
| --- | ---: | --- | --- |
| [W4L-d1](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean) | 1,423 | `cd25f8be312ad4420a7f2e17855a5b25f8acd303b8ce7ddcc18ff66f6e6df569` | `357024e2cdddd959c17f39f07b6479e0b1ec9a25b36600f77466ff827d5bb595` |
| [W5-02](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean) | 1,130 | `6a4700ab781d26dcecf59bad9610ea91a6d9bdc8ec03443f9e670b47dbc16a75` | `45cb986ed703038ae9a41c3ae28c9d4a39be3a6c9d2dbb418d2b3fe60dc0bdbf` |

| Target | Toolkit exit | Lean compile exit | Errors | Warnings | Compile seconds | Toolkit axiom pass, exit / seconds | `leanchecker -v`, exit / seconds |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| W4L-d1 | 0 | 0 | 0 | 0 | 10.944 | 0 / 3.854 | **0 / 26.647** |
| W5-02 | 0 | 0 | 0 | 0 | 11.588 | 0 / 3.745 | **0 / 26.507** |

The fresh candidate compile logs contain only their four and one informational `#print axioms` messages. With the pinned binary directory first on `PATH`, each checker printed `replaying` followed by its exact module name and produced empty stderr. Times are measured wall seconds from this run. Replay covered the two candidate objects. The 8,908 supplied public package objects, including 8,530 Mathlib objects, separately matched the successful local build receipts by SHA-256.

- Lean release `4.34.1` reported commit `5045d0056413266e57c625dcd7c365b10e377c52`. The compiler and checker SHA-256 values were `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554` and `cfde41cb11dde58c84e9c60c551fd104bb2fc1104ad44dca932a923120272a35`.
- The Mathlib checkout and the dependency lock both gave `d13f23b723b8a846827a245b89c10fc7d3f11612`, the requested `v4.34.1` pin. The root `Mathlib.olean` SHA-256 was `14aeb8d4c69f45d6d9a29adf04bb5fa23de9a50e1ca7afe3e26316abc69146fe`.

| Unmodified archive | Source SHA-256 | Supplied and independently rebuilt object SHA-256 |
| --- | --- | --- |
| [EffectiveFaltingsCosets](../../statements_only/statements_only/EffectiveFaltingsCosets.lean) | `51fd4eed0ad55569f90d76bbef394f6541ec0a6194cb39dc4c743f999685a3cb` | `774731f1c3bc65db2de0930f0da8693e692e94117ed7d8d0d7de0ba614c27eaf` |
| [VojtaConjecture](../../statements_only/statements_only/VojtaConjecture.lean) | `85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd` | `07a80d83006df0dd219ff0941a00a74b3b6174002c2c8a859e1a5ef57e8721d5` |
| [AbcInequalityRelative](../../statements_only/statements_only/AbcInequalityRelative.lean) | `1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185` | `a43915a6ab1c8890aadb337b97d993259792be71f6b7b5b61462ef204259f10d` |
| [EffectiveMordellSharp](../../statements_only/statements_only/EffectiveMordellSharp.lean) | `4f9466274fd650396006e1d18a877d755c09e73ea7d721bc511311e0a1590566` | `cbc9e4d195a672772b7ba26429737f9151fd1e2b07e6b8054145de4eb220203a` |

## Declaration coverage and positive controls

| Target | Source theorems, public + private | Generated theorem declarations | Stored theorem declarations | Other stored declarations | All checked |
| --- | --- | ---: | ---: | ---: | ---: |
| W4L-d1 | 68 + 0 | 131 | 199 | 1 | **200** |
| W5-02 | 28 + 19 | 47 | 94 | 12 | **106** |
| Total | **96 + 19 = 115** | 178 | **293** | 13 | **306** |

For each module I enumerated `Environment.header.moduleData[idx].constNames`, verified that it equaled `constants.map (·.name)`, checked ownership, looked up every kernel name, and ran `Lean.collectAxioms`. Each module had one extra code-generation name with no additional kernel declaration. An independent `#print axioms` run on every recorded name and on the four controls agreed entry by entry, including mangled private names. Its 310-result transcript has SHA-256 `8f5ad6bf4d143eb722de0d2fcccf9a35a9cbc869382878248b47b551e4222572`. The appendix gives the individual candidate results.

**All 306 have zero `sorryAx`, zero custom axioms and zero paths to an archived `*.statement`.** For the last check I extracted `ConstantInfo.getUsedConstantsAsSet` edges from types and values, including opaque values, for both candidates and the four archives. From each individual declaration I walked the graph against all 41 forbidden archive endpoint names. Only the four specified archives were loaded. Their only substantive direct import was `Mathlib`. The pinned package objects precede all four archives, so a path entering those packages cannot return to a candidate or archive. I checked four deliberately contaminated scratch theorems and a fifth whose dependency on `EffectiveMordellSharp.statement` passes through another scratch theorem. Each produced `sorryAx` and reached the correct endpoint.

| Positive control | `Lean.collectAxioms` and `#print axioms` |
| --- | --- |
| [EffectiveFaltingsCosets.statement](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L428-L431) | `propext, sorryAx, Classical.choice, Quot.sound` |
| [VojtaConjecture.statement](../../statements_only/statements_only/VojtaConjecture.lean#L388) | `propext, sorryAx, Classical.choice, Quot.sound` |
| [AbcInequalityRelative.statement](../../statements_only/statements_only/AbcInequalityRelative.lean#L67-L70) | `propext, sorryAx, Classical.choice, Quot.sound` |
| [EffectiveMordellSharp.statement](../../statements_only/statements_only/EffectiveMordellSharp.lean#L121-L124) | `propext, sorryAx, Classical.choice, Quot.sound` |

The toolkit reports 68 and 29 theorem checks. Its W5 transcript checks the public endpoint twice because a declaration-shaped example appears in the module docstring. It covers 28 distinct public W5 proofs. Source enumeration stripped comments and matched each of the 115 authored theorem names to exactly one stored theorem, including all 19 private W5 proofs. [Docstring](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L4-L24) · [Actual endpoint](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1104-L1128) · *Toolkit enumeration* *(private archive)*

## Exact theorem types

Two independent Lean files imported only the respective candidate and its pinned archive modules. Each ascribed the unapplied exported constant to a separately written locked type. I also compared the stored expression for each theorem type against the independently elaborated expression, including its quantifiers and constant references. All five comparisons passed, with empty universe-parameter lists. The W5 probe used two independently typed theorem declarations for the structural comparison, avoiding proof factoring inside a scratch proposition definition.

| Export | Exact interface and archive identity |
| --- | --- |
| [constantZero_zero](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L806-L810) | `EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero 0 = 0`. The stored type refers to this exact archive definition. |
| [constantZero_sandwich](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L812-L816) | For every natural `k` with `1 ≤ k`, `tower 6 (1000*k^8+4) < constantZero k ∧ constantZero k < tower 6 (1000*k^8+5)`. Both tower occurrences are `VojtaConjecture.AbcStatement.tower`. |
| [vojta_threeFold_gt_relativeAbc_at_Q](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1043-L1049) | For all natural `b,j`, `2^2^((1+3).factorial^160*(0+2)^2) < VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold b j`. The left side is an inline natural expression in the archived abc definition. |
| [effectiveFaltingsCosets_ackermann_conjunct](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1384-L1388) | `∀ j b : ℕ, jump^[j] vojtaConst b ≤ _root_.ack (12+j) (b+5)`. The stored names are `EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump` and `EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst`. Global `ack` belongs to `Mathlib.Computability.Ackermann`. |
| [effectiveMordellSharp_implies_uniform_fixed_slope_abc](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1104-L1108) | One hypothesis, `EffectiveMordellSharp.Statement`. The next expression is the archived `AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt ((3 : ℝ)^(2^420)) ((3 : ℝ)^(2^420)) (3^(2^420)) (2^55)`. The last two arguments are naturals. |

For W4 the independent check reduced `AbcRelativeFixedDegree` by `rfl` to its complete quantified `RelativeAt` formula, with both constants in their proper slots, and specialized it at `r=1,n=0`. That identifies the comparison's left side with **C**, the outer double power, at those indices. The B59 theorem's type and proof have no reference to an abc declaration, even though the module imports the abc archive. The separate bridge is what ties that inline expression to the actual archive. For the Ackermann target, Lean also accepted `h.2.1` at the same exact type for `h : ExplicitWith vojtaConst`. The exported proof needs no such `h`. [Relative coefficients](../../statements_only/statements_only/AbcInequalityRelative.lean#L22-L37) · [Jump](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L63-L67) · [Base and seven jumps](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L371-L386) · [Conjunct position](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L412-L418)

For W5, `rfl` separately checked the entire source conjunction and expanded `AllFieldsAt A B C E` for general parameters. It quantifies over every `F : Type` with `[Field F] [NumberField F]` and every `x : F` with `x ≠ 0, x ≠ 1`. The right side is `A·rad_F(x) + B·log|disc F|/[F:ℚ] + C·(1+log [F:ℚ])^E`. The height and radical are the exact `AbcInequalityRelative.AbcStatement` definitions. Checking the alternative qualified name from the brief in a separate file exited 1 with one unknown-identifier error. [Source premise](../../statements_only/statements_only/EffectiveMordellSharp.lean#L103-L124) · [Height and radical](../../statements_only/statements_only/AbcInequalityRelative.lean#L10-L18) · [Target](../../statements_only/statements_only/AbcInequalityRelative.lean#L40-L49)

The only W4 definition is the tower abbreviation. W5 builds values of existing archive or Mathlib types, including a valuation, height-one prime, place and submodule. It introduces no new structure declaration or standalone predicate in the theorem hypotheses. The witness and counterexample probes below therefore test the actual archived conditions. [Witness rule](../../tools/spec_integrity_checklist.md#L10-L16)

## W4L-d1 mathematical review

**Zero and the strict sandwich.** The helper `T` is a reducible abbreviation of the archive tower. Unfolding `constantZero` gives the archive's `constantH`, `constantC`, `constantM`, diagonal comparison and auxiliary double exponential. The outer factor `10^4 k^8` gives zero at `k=0` for any inner function. A scratch proof refuted the proposed strict lower bound there and confirmed positivity at `k=1`. [Archive definitions](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L320-L355) · [Tower abbreviation and monotonicity](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L13-L80) · [Zero and expansion](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L372-L426)

For `x=1000k^8+4`, `s=T₃(x)` and `n=20s⁴`, the proof establishes `2ⁿ < D(n) ≤ 2^(n^22)` in the required ranges. The lower estimate retains the `(2b)^b` factor and the archive's final `+100`. The upper estimate bounds `E, Ab, H, Y` in sequence using positive integer powers. With `q=100000·(2sD(n))+100000` and `A=T₂(q)`, it proves `T₆(x)<A<constantZero(k)` and `constantZero(k)≤A^10<T₂(q+4)<T₆(x+1)`. The critical one-step shift uses `T₂(x+1)=T₂(x)²` and `114<T₂(x)`. Every threshold follows from `k≥1`. The older numerical diagonal check samples three inputs. The Lean proof covers the full quantified domain. [Diagonal lower and upper bounds](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L82-L370) · [Lower sandwich](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L812-L899) · [Upper sandwich and strictness](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L900-L1041) · [Earlier numerical check](../checks/webui_audit_w2_05_08_carbon_check.py#L501-L523)

**The Vojta comparison.** The archive's `threeFold b j` is `T₃((j+2)^(2^(2·10^15·(b+1)^5)))`. The proof passes through `24^160·4 < 2^802 < 2^(2·10^15)` and uses strict monotonicity twice at the outside. The quantifiers include `b=j=0`. Independently, Lean proved that for *each fixed* `b,j` some larger accuracy index `n` makes the degree-one abc constant exceed that same `threeFold b j`. The `[lean-direct]` claim is the numerical obstruction at `(r,n)=(1,0)`. Deductions about a Vojta specialization on a variety also require its geometric and height hypotheses. [Archived threeFold](../../statements_only/statements_only/VojtaConjecture.lean#L258-L264) · [Integer exponent comparison](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L428-L436) · [Endpoint](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1043-L1073) · [Prose comparison and its scope](../wave-03/webui_audit_w3_02_04_carbon.md#L158-L163)

**The Ackermann conjunct.** The archive defines `J(G)(b)=G^[G^[99] b] b`. The proof bounds the primitive-element, norm-form and relative constants, proves `blockSize t≥1`, and applies the strict sandwich to every `t≤b` in the actual `range (b+1)` sum. It includes the separate `(b+2)^(b+2)` term. Row four satisfies `ack 4 n + 3 = T_(n+1)(4)`. These facts put the full base bound below two row-four iterations at `b+20`. [Auxiliary arithmetic](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L438-L799) · [Full base-bound estimate](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1077-L1210)

A pointwise hypothesis `G(x)≤(ack m)^[2](x+C)` bounds the iterates using monotonicity of the dominating Ackermann row. It works for arbitrary `G` satisfying that inequality. The inner 99 iterations cost 297 row iterations. The jump raises the row by one with a shift allowance of 300. After `r=7+j` jumps the row is `11+j` and the shift is `20+300(7+j)`. Row doubling, anchored by `ack 4 1 = 65533`, absorbs the shift at `ack (12+j) (b+3)`. Two further row iterations give `b+5` exactly. All large terms stay symbolic. Scratch verified `J(Nat.succ)(b)=2b+99` and the endpoint `vojtaConst 0 ≤ ack 12 5`. Replacing `vojtaConst` by an arbitrary function fails already at `j=b=0` by assigning the constant function `ack 12 5+1`. The theorem establishes the numerical conjunct unconditionally. The computability, coset and geometric clauses remain separate archive obligations. [Jump induction](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1212-L1313) · [Shift and final proof](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1315-L1418) · [Full archive proposition](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L412-L429)

## W5-02 mathematical review

**Cubic and field of functions.** Over a field the polynomial is `X₀X₁−X₀²X₁−1`. The support calculation gives coefficients in `{0,1,−1}`, all of absolute logarithmic height zero. Scratch proved `totalDegree = 3` over every field using the nonzero coefficient at `X₀²X₁`. The archive application needs only `≤3`. Over the algebraic numbers a change of variables presents the cubic as `aX−1` over a polynomial domain with `a≠0`. Degree additivity and constant coefficient `−1` force a degree-zero factor to be a unit. The generic point uses `t` and `1/(t(1−t))`. Polynomial evaluation proves transcendence of `t`, and numerators and denominators prove these coordinates generate the entire rational function field. Scratch exhibited the rational point `(2,−1/2)` and proved that no second coordinate works above `0` or `1`. The stronger claim that degree three is minimal among *all* suitable plane models is a separate claim in the earlier prose. [Cubic and coefficients](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L37-L149) · [Irreducibility](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L153-L258) · [Field and generic point](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L957-L1018) · [Earlier symbolic check](../checks/webui_audit_w4_05_06_carbon_check.py#L712-L716) · [Prose degree claim](../wave-04/webui_audit_w4_05_06_carbon.md#L201-L206)

**Normalized places.** The archive uses surjective valuations into `ℤᵐ⁰` that equal one on every nonzero algebraic constant. Equality is equality of the underlying valuations. At infinity the value is zero on zero and `exp(intDegree f)` otherwise. Powers `tⁿ` realize the whole nonzero value group. The finite place at `a` comes from the nonzero prime ideal `(X−a)`. The value on `t−a` is `exp(−1)`, and its integer powers realize all exponents. At another finite place the same linear factor has value one. Scratch showed that squaring the infinity valuation misses `exp(1)`, explicitly ruling out duplicate rescalings. [Archive Place and Genus](../../statements_only/statements_only/EffectiveMordellSharp.lean#L48-L56) · [Both constructions and their values](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L262-L410)

Factorization over the algebraically closed constant field determines a valuation on every polynomial from its values on the linear factors, and hence on every fraction. If `v(t)>1` all linear factors have its value. Otherwise, at least one linear factor has value below one. Two distinct exceptional factors would give a nonzero constant difference of value below one. Surjectivity forces the gcd of possible exponents to be one, fixing the positive or negative unit step. The argument handles zero functions and nonzero constants explicitly. It proves exhaustive classification over the archive's precise constant field and value group. [Factorization, normalization and classification](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L414-L596)

**Genus and poles.** For a signed divisor `D` the multiplier is the product of `(t−a)^D(a)` over finite support, with factor one at infinity. It is nonzero, has finite-place value `exp(−D(a))`, and has infinity value `exp(deg D−D(∞))`. Multiplication identifies the archive's bounded functions with polynomials of degree at most `deg D` when `deg D≥0`. The key reverse implication uses coprime reduced numerator and monic denominator. A nonconstant denominator has a root and violates finite integrality there. The valuation-bounded set is a submodule, so taking its span preserves it. The two-sided linear equivalence with `degreeLT (d+1)` gives rank `d+1` with the explicit threshold `N=0`. [Divisor multiplier](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L600-L712) · [Denominator criterion and submodule](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L714-L796) · [Linear equivalence and rank](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L798-L883)

Scratch tested `D=[∞]−[0]`. It has degree zero, admits `t` and excludes the constant one. A second probe proved `Genus Ω g → g=0` on this field. A multiple of `[∞]` reaches the maximum of the two purported genus thresholds, so moving the existential threshold cannot make a false genus pass. For the two coordinates scratch independently proved equality of the actual pole set to `{placeInf, placeFin 0, placeFin 1}`, proved that set has `encard = 3`, and excluded `placeFin 2`. At infinity the second coordinate has value `exp(−2)` and `t` has the pole. At `0` and `1` the inverse product has the pole. Distinctness follows from the normalized linear-factor values. This supplies both the genus and the strict hyperbolicity test `2 < 2·0+3` in the archive's `Type'`. [Archive type](../../statements_only/statements_only/EffectiveMordellSharp.lean#L87-L93) · [Pole-set equality and cardinality](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L885-L955) · [Witness assembly](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1001-L1018)

**Radical, heights and the implication.** For `z≠0`, a numerator and a nonzero denominator show that every prime with `v(z)≠1` divides their nonzero product ideal. Taking the union for `x` and `x−1` gives a finite `S` under precisely the archive exclusions. Outside `S` both factors are units. The sign change from `x−1` to `1−x` preserves valuation, so both point coordinates are integral. The proof turns the exact conditional `finsum` into the finite sum over `S` and keeps the divisor `[F:ℚ]`. The two archive height functions agree by `rfl`. At `x=2` over `ℚ`, an independent probe identified the entire bad support as the single prime `(2)` of norm two and obtained both height and radical equal to `log 2 > 0`. Consequently `AllFieldsAt 0 0 0 E` is false for every `E`. [Support and height bridge](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1022-L1085) · [Archived height definitions](../../statements_only/statements_only/EffectiveMordellSharp.lean#L10-L16) · [Relative radical](../../statements_only/statements_only/AbcInequalityRelative.lean#L10-L18)

The proof extracts `h.2.2`, embeds each `F` into the algebraic numbers to check the geometric type, and applies `Siegel` over the original `F` at `δ=3, g=0, n=3, H=0` and coordinate zero. It unfolds the archive field term and distributes an abstract factor using `Nat.cast_pow`. This retains the discriminant term, the field-degree term and all three identical coefficients. A separate scratch proof started with `Siegel` alone and derived the same `AllFieldsAt` conclusion. The global arithmetic premise remains conditional. The output's slope is fixed and large. The archive's `SlopeOneExplicit` and `SlopeTwoExplicit` families impose different coefficient functions. [Archive Siegel and field term](../../statements_only/statements_only/EffectiveMordellSharp.lean#L100-L111) · [Final assembly](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1087-L1128) · [Slope families](../../statements_only/statements_only/AbcInequalityRelative.lean#L43-L67)

## Reproduction

With `LEAN4341_BIN` set to the pinned compiler, run the following from the repository root. The scratch audit imported only the target being checked for each exact-type and mathematical test. The inventory driver imported both targets to enumerate and cross-check their serialized declarations.

```sh
r=$(mktemp -d /tmp/gateb-audit4.XXXXXXXX)
export TMPDIR="$r" PYTHONDONTWRITEBYTECODE=1 LEAN4341_WORK_DIR="$r/archive"
export PATH="$(dirname "$LEAN4341_BIN"):$PATH"
python3 tools/lean_4341_toolkit.py init-statements --jobs 2 --modules \
  EffectiveFaltingsCosets VojtaConjecture AbcInequalityRelative EffectiveMordellSharp
for m in DirectArrow_ConstantSpine_Vojta DirectArrow_MordellSharp_FixedSlopeAbc_Complete
do
  python3 tools/lean_4341_toolkit.py compile "attacks/lean_direct/$m.lean" \
    --out-dir "$r/$m" --timeout 240
  LEAN_PATH="$r/$m/lib:$r/archive/lib:$r/archive/pinned-deps" leanchecker -v "$m"
done
```

The local run is retained at `/tmp/gateb-abe9107-audit4.Nm5iMYo2`. The two `ExactW*.lean` files check the interfaces. `Geometry.lean`, `Arithmetic.lean`, `DegreeAndSiegel.lean` and `AdversarialW4.lean` contain the mathematical probes. `Stored.lean`, `summarize.py` and `AllPrint.lean` produced the reachability checks, declaration inventory and axiom transcript.

The independent collector used the following Lean operations. The graph check traversed each emitted edge whose owner was a candidate or archive, starting separately at each listed declaration. A missing local dependency or mismatched owner caused the driver to fail.

```lean
let env ← getEnv
let some idx := env.getModuleIdx? mod | throwError "missing module"
let md := env.header.moduleData[idx.toNat]!
unless md.constNames == md.constants.map (·.name) do throwError "name mismatch"
for ci in md.constants do
  let n := ci.name
  let axs ← Lean.collectAxioms n
  let deps := ci.getUsedConstantsAsSet.toList
  -- Emit the kernel name, kind, axioms and dependencies.
```

## Per-declaration results

The inventory below accounts for every stored entry, including generated proof terms. Every axiom set is transitive. `P` denotes `propext`, `C` denotes `Classical.choice`, `Q` denotes `Quot.sound`, and `∅` denotes the empty set. A linked declaration is written in the source. Each generated declaration appears on its own row.

<details>
<summary>W4L-d1 · 200 stored declarations</summary>

| Declaration | Visibility | Kind | Axioms | Source |
| --- | --- | --- | --- | --- |
| `ConstantSpineVojtaHelpers.T` | public | definition | P | [L15](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L15) |
| `ConstantSpineVojtaHelpers.nat_le_two_pow` | public | theorem | P | [L17](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L17) |
| `ConstantSpineVojtaHelpers.nat_lt_two_pow` | public | theorem | P | [L20](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L20) |
| `ConstantSpineVojtaHelpers.two_pow_mono` | public | theorem | P | [L23](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L23) |
| `ConstantSpineVojtaHelpers.two_pow_strict` | public | theorem | PCQ | [L26](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L26) |
| `ConstantSpineVojtaHelpers.pow_mono_exp` | public | theorem | P | [L29](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L29) |
| `ConstantSpineVojtaHelpers.one_le_pow_of_one_le` | public | theorem | P | [L32](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L32) |
| `ConstantSpineVojtaHelpers.pow_self_mono` | public | theorem | P | [L35](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L35) |
| `ConstantSpineVojtaHelpers.mul_le_two_pow` | public | theorem | P | [L38](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L38) |
| `ConstantSpineVojtaHelpers.add_le_two_pow` | public | theorem | P | [L44](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L44) |
| `ConstantSpineVojtaHelpers.pow_le_two_pow` | public | theorem | P | [L54](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L54) |
| `ConstantSpineVojtaHelpers.tower_mono` | public | theorem | P | [L60](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L60) |
| `ConstantSpineVojtaHelpers.tower_strict` | public | theorem | PCQ | [L69](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L69) |
| `ConstantSpineVojtaHelpers.tower_two_succ` | public | theorem | P | [L78](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L78) |
| `ConstantSpineVojtaHelpers.diagonal_comparison_lower` | public | theorem | PQ | [L82](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L82) |
| `ConstantSpineVojtaHelpers.diagonal_comparison_lower._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_lower._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_lower._proof_1_3` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_lower._proof_1_4` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_lower._proof_1_5` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_lower._proof_1_6` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_lower._proof_1_7` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper` | public | theorem | PQ | [L154](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L154) |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_10` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_11` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_12` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_3` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_4` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_5` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_6` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_7` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_8` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.diagonal_comparison_upper._proof_1_9` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.constantH_zero` | public | theorem | P | [L372](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L372) |
| `ConstantSpineVojtaHelpers.ten_mul_le_tower_three` | public | theorem | PQ | [L376](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L376) |
| `ConstantSpineVojtaHelpers.ten_mul_le_tower_three._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.auxiliary_ge_two` | public | theorem | P | [L390](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L390) |
| `ConstantSpineVojtaHelpers.auxiliary_eq_tower_two` | public | theorem | P | [L397](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L397) |
| `ConstantSpineVojtaHelpers.pow_ten_lt_tower_two_add_four` | public | theorem | PCQ | [L401](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L401) |
| `ConstantSpineVojtaHelpers.pow_ten_lt_tower_two_add_four._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.constantZero_eq_expanded` | public | theorem | P | [L410](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L410) |
| `ConstantSpineVojtaHelpers.fixed_exponent_lt` | public | theorem | PCQ | [L428](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L428) |
| `ConstantSpineVojtaHelpers.lt_ack` | public | theorem | PQ | [L440](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L440) |
| `ConstantSpineVojtaHelpers.lt_ack._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.lt_ack._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.lt_ack._proof_1_3` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_step_lt` | public | theorem | PQ | [L460](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L460) |
| `ConstantSpineVojtaHelpers.ack_step_lt._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_col_mono` | public | theorem | PQ | [L469](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L469) |
| `ConstantSpineVojtaHelpers.ack_col_mono._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_col_mono._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_le_next_row` | public | theorem | PQ | [L483](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L483) |
| `ConstantSpineVojtaHelpers.ack_le_next_row._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_le_next_row._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_row_mono` | public | theorem | PQ | [L494](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L494) |
| `ConstantSpineVojtaHelpers.ack_row_mono._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_row_mono._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.iterate_mono` | public | theorem | ∅ | [L507](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L507) |
| `ConstantSpineVojtaHelpers.iterate_inflationary` | public | theorem | ∅ | [L518](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L518) |
| `ConstantSpineVojtaHelpers.ack_iter_start` | public | theorem | PQ | [L526](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L526) |
| `ConstantSpineVojtaHelpers.ack_iter_start._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_iter_le` | public | theorem | PQ | [L535](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L535) |
| `ConstantSpineVojtaHelpers.ack_one_eq` | public | theorem | PQ | [L542](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L542) |
| `ConstantSpineVojtaHelpers.ack_two_eq` | public | theorem | PQ | [L547](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L547) |
| `ConstantSpineVojtaHelpers.ack_two_eq._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.double_le_two_pow` | public | theorem | PQ | [L555](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L555) |
| `ConstantSpineVojtaHelpers.double_le_two_pow._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.double_le_two_pow._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.double_le_two_pow._proof_1_3` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.add_three_le_two_pow` | public | theorem | PQ | [L569](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L569) |
| `ConstantSpineVojtaHelpers.add_three_le_two_pow._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.add_three_le_two_pow._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.add_three_le_two_pow._proof_1_3` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.sq_le_two_pow` | public | theorem | PCQ | [L583](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L583) |
| `ConstantSpineVojtaHelpers.sq_le_two_pow._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.sq_le_two_pow._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.tower_add` | public | theorem | P | [L599](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L599) |
| `ConstantSpineVojtaHelpers.tower_four_lower` | public | theorem | PQ | [L609](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L609) |
| `ConstantSpineVojtaHelpers.tower_four_lower._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.tower_four_lower._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.tower_four_step` | public | theorem | PQ | [L620](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L620) |
| `ConstantSpineVojtaHelpers.tower_four_step._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.tower_four_height_mono` | public | theorem | PQ | [L626](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L626) |
| `ConstantSpineVojtaHelpers.tower_four_height_mono._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.tower_four_height_mono._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.tower_one_le` | public | theorem | P | [L639](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L639) |
| `ConstantSpineVojtaHelpers.tower_height_mono` | public | theorem | PQ | [L646](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L646) |
| `ConstantSpineVojtaHelpers.tower_height_mono._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.tower_height_mono._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.tower_two_input_le_four_height` | public | theorem | PQ | [L664](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L664) |
| `ConstantSpineVojtaHelpers.tower_two_input_le_four_height._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.tower_two_input_le_four_height._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.tower_two_input_le_four_height._proof_1_3` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_three_shifted` | public | theorem | PQ | [L677](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L677) |
| `ConstantSpineVojtaHelpers.ack_three_shifted._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_four_tower` | public | theorem | PQ | [L686](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L686) |
| `ConstantSpineVojtaHelpers.primitive_bound` | public | theorem | P | [L696](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L696) |
| `ConstantSpineVojtaHelpers.norm_bound` | public | theorem | P | [L704](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L704) |
| `ConstantSpineVojtaHelpers.crel_bound` | public | theorem | PQ | [L713](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L713) |
| `ConstantSpineVojtaHelpers.crel_bound._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.blockSize_bound` | public | theorem | PQ | [L724](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L724) |
| `ConstantSpineVojtaHelpers.blockSize_bound._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.blockSize_bound._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.blockSize_pos` | public | theorem | PQ | [L744](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L744) |
| `ConstantSpineVojtaHelpers.blockSize_pos._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.constant_input_bound` | public | theorem | PQ | [L754](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L754) |
| `ConstantSpineVojtaHelpers.constant_input_bound._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.linear_exp_le` | public | theorem | PQ | [L765](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L765) |
| `ConstantSpineVojtaHelpers.linear_exp_le._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.linear_exp_le._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.master_height_room` | public | theorem | PQ | [L775](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L775) |
| `ConstantSpineVojtaHelpers.master_height_room._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.master_height_room._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.self_pow_le_tower_three` | public | theorem | PCQ | [L793](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L793) |
| `constantZero_zero` | public | theorem | P | [L806](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L806) |
| `constantZero_sandwich` | public | theorem | PCQ | [L812](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L812) |
| `constantZero_sandwich._proof_1_1` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_10` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_11` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_12` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_13` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_14` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_15` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_16` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_17` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_18` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_19` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_2` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_20` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_3` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_4` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_5` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_6` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_7` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_8` | public | theorem | PQ | generated |
| `constantZero_sandwich._proof_1_9` | public | theorem | PQ | generated |
| `vojta_threeFold_gt_relativeAbc_at_Q` | public | theorem | PCQ | [L1043](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1043) |
| `vojta_threeFold_gt_relativeAbc_at_Q._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four` | public | theorem | PCQ | [L1077](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1077) |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_10` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_13` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_14` | public | theorem | PCQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_15` | public | theorem | PCQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_16` | public | theorem | PCQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_17` | public | theorem | PCQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_18` | public | theorem | PCQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_19` | public | theorem | PCQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_20` | public | theorem | PCQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_21` | public | theorem | PCQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_3` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_4` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_5` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_6` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_7` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_8` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._proof_1_9` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._simp_1_11` | public | theorem | PCQ | generated |
| `ConstantSpineVojtaHelpers.baseBound_ack_four._simp_1_12` | public | theorem | P | generated |
| `ConstantSpineVojtaHelpers.ack_iter_two_four_lower` | public | theorem | PQ | [L1212](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1212) |
| `ConstantSpineVojtaHelpers.ack_iter_two_four_lower._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.iterate_bounded_by_ack` | public | theorem | PQ | [L1223](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1223) |
| `ConstantSpineVojtaHelpers.iterate_bounded_by_ack._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.iterate_bounded_by_ack._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.iterate_bounded_by_ack._proof_1_3` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.iterate_bounded_by_ack._proof_1_4` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.iterate_bounded_by_ack._proof_1_5` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.jump_stable` | public | theorem | PQ | [L1257](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1257) |
| `ConstantSpineVojtaHelpers.jump_stable._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.jump_stable._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.jump_stable._proof_1_3` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.iterated_jump_base_bound` | public | theorem | PCQ | [L1294](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1294) |
| `ConstantSpineVojtaHelpers.iterated_jump_base_bound._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.iterated_jump_base_bound._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.iterated_jump_base_bound._proof_1_3` | public | theorem | PCQ | generated |
| `ConstantSpineVojtaHelpers.ack_row_three_doubles` | public | theorem | PQ | [L1315](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1315) |
| `ConstantSpineVojtaHelpers.ack_row_three_doubles._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_row_three_doubles._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_four_one` | public | theorem | PQ | [L1331](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1331) |
| `ConstantSpineVojtaHelpers.ack_four_one._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_four_one._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.ack_twelve_three` | public | theorem | PQ | [L1340](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1340) |
| `ConstantSpineVojtaHelpers.ack_twelve_three._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.linear_shift_numeric` | public | theorem | PQ | [L1346](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1346) |
| `ConstantSpineVojtaHelpers.linear_shift_numeric._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.final_shift_absorbed` | public | theorem | PQ | [L1355](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1355) |
| `ConstantSpineVojtaHelpers.final_shift_absorbed._proof_1_1` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.final_shift_absorbed._proof_1_2` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.final_shift_absorbed._proof_1_3` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.final_shift_absorbed._proof_1_4` | public | theorem | PQ | generated |
| `ConstantSpineVojtaHelpers.final_shift_absorbed._proof_1_5` | public | theorem | PQ | generated |
| `effectiveFaltingsCosets_ackermann_conjunct` | public | theorem | PCQ | [L1384](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1384) |
| `effectiveFaltingsCosets_ackermann_conjunct._proof_1_1` | public | theorem | PQ | generated |
| `effectiveFaltingsCosets_ackermann_conjunct._proof_1_2` | public | theorem | PCQ | generated |
| `effectiveFaltingsCosets_ackermann_conjunct._proof_1_3` | public | theorem | PCQ | generated |
| `effectiveFaltingsCosets_ackermann_conjunct._proof_1_4` | public | theorem | PCQ | generated |
| `EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH.eq_1` | public | theorem | P | generated |

</details>

<details>
<summary>W5-02 · 106 stored declarations</summary>

| Declaration | Visibility | Kind | Axioms | Source |
| --- | --- | --- | --- | --- |
| `W502Complete.AlgNum` | public | definition | PCQ | [L37](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L37) |
| `W502Complete.Ω₀` | public | definition | PCQ | [L38](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L38) |
| `W502Complete.cubic` | public | definition | PCQ | [L42](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L42) |
| `W502Complete.cubic._proof_1` | public | theorem | P | generated |
| `W502Complete.cubic.eq_1` | public | theorem | PCQ | generated |
| `W502Complete.map_cubic` | public | theorem | PCQ | [L45](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L45) |
| `W502Complete.eval_cubic` | public | theorem | PCQ | [L49](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L49) |
| `W502Complete.exp11` | private | definition | PCQ | [L59](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L59) |
| `W502Complete.exp11.eq_1` | private | theorem | PCQ | generated |
| `W502Complete.exp21` | private | definition | PCQ | [L60](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L60) |
| `W502Complete.exp21.eq_1` | private | theorem | PCQ | generated |
| `W502Complete.cubic_eq_monomials` | private | theorem | PCQ | [L62](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L62) |
| `W502Complete.exp11_ne_exp21` | private | theorem | PCQ | [L86](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L86) |
| `W502Complete.exp11_ne_zero` | private | theorem | PCQ | [L91](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L91) |
| `W502Complete.exp21_ne_zero` | private | theorem | PCQ | [L96](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L96) |
| `W502Complete.cubic_coeff_cases` | public | theorem | PCQ | [L101](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L101) |
| `W502Complete.cubic_coeff_cases._simp_1_1` | public | theorem | PCQ | generated |
| `W502Complete.cubic_coeff_cases._simp_1_2` | public | theorem | PCQ | generated |
| `W502Complete.cubic_coeff_cases._simp_1_3` | public | theorem | PCQ | generated |
| `W502Complete.cubic_totalDegree_le` | public | theorem | PCQ | [L116](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L116) |
| `W502Complete.cubic_totalDegree_le._proof_1_1` | public | theorem | PCQ | generated |
| `W502Complete.cubic_totalDegree_le._proof_1_2` | public | theorem | PCQ | generated |
| `W502Complete.cubic_totalDegree_le._proof_1_3` | public | theorem | PCQ | generated |
| `W502Complete.cubic_totalDegree_le._proof_1_4` | public | theorem | PCQ | generated |
| `W502Complete.cubic_coeff_height_le_zero` | public | theorem | PCQ | [L142](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L142) |
| `W502Complete.irreducible_C_mul_X_sub_one` | public | theorem | PCQ | [L153](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L153) |
| `W502Complete.irreducible_C_mul_X_sub_one._proof_1_1` | public | theorem | PCQ | generated |
| `W502Complete.irreducible_C_mul_X_sub_one._proof_1_2` | public | theorem | PCQ | generated |
| `W502Complete.irreducible_cubic_algNum` | public | theorem | PCQ | [L228](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L228) |
| `W502Complete.algMap_eq_poly_C` | private | theorem | PCQ | [L262](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L262) |
| `W502Complete.linear_eq_poly` | private | theorem | PCQ | [L266](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L266) |
| `W502Complete.linear_ne_zero` | private | theorem | PCQ | [L271](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L271) |
| `W502Complete.valInf` | public | definition | PCQ | [L278](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L278) |
| `W502Complete.valInf._proof_1` | public | theorem | PCQ | generated |
| `W502Complete.valInf._proof_2` | public | theorem | PCQ | generated |
| `W502Complete.valInf._proof_3` | public | theorem | PCQ | generated |
| `W502Complete.valInf._proof_4` | public | theorem | PCQ | generated |
| `W502Complete.valInf._proof_5` | public | theorem | PCQ | generated |
| `W502Complete.valInf._proof_6` | public | theorem | PCQ | generated |
| `W502Complete.valInf_of_ne_zero` | public | theorem | PCQ | [L306](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L306) |
| `W502Complete.placeInf` | public | definition | PCQ | [L312](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L312) |
| `W502Complete.placeInf._proof_1` | public | theorem | PCQ | generated |
| `W502Complete.placeInf_apply_X` | public | theorem | PCQ | [L327](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L327) |
| `W502Complete.placeInf_apply_linear` | public | theorem | PCQ | [L334](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L334) |
| `W502Complete.specFin` | public | definition | PCQ | [L341](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L341) |
| `W502Complete.specFin._proof_1` | public | theorem | PCQ | generated |
| `W502Complete.specFin._proof_2` | public | theorem | PCQ | generated |
| `W502Complete.specFin.eq_1` | public | theorem | PCQ | generated |
| `W502Complete.X_sub_C_notMem_specFin_of_ne` | private | theorem | PCQ | [L348](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L348) |
| `W502Complete.C_notMem_specFin` | private | theorem | PCQ | [L357](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L357) |
| `W502Complete.placeFin` | public | definition | PCQ | [L366](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L366) |
| `W502Complete.placeFin._proof_1` | public | theorem | PCQ | generated |
| `W502Complete.placeFin._proof_2` | public | theorem | PCQ | generated |
| `W502Complete.placeFin._proof_3` | public | theorem | PCQ | generated |
| `W502Complete.placeFin_apply_linear_self` | public | theorem | PCQ | [L382](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L382) |
| `W502Complete.placeFin_apply_linear_ne` | public | theorem | PCQ | [L389](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L389) |
| `W502Complete.placeInf_ne_placeFin` | public | theorem | PCQ | [L395](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L395) |
| `W502Complete.placeInf_ne_placeFin._proof_1_1` | public | theorem | PQ | generated |
| `W502Complete.placeFin_injective` | public | theorem | PCQ | [L403](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L403) |
| `W502Complete.placeFin_injective._proof_1_1` | public | theorem | PQ | generated |
| `W502Complete.place_apply_poly` | public | theorem | PCQ | [L414](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L414) |
| `W502Complete.place_ext_of_linear` | public | theorem | PCQ | [L436](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L436) |
| `W502Complete.unit_step_of_linear_powers` | private | theorem | PCQ | [L455](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L455) |
| `W502Complete.place_const_le_one` | private | theorem | PCQ | [L492](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L492) |
| `W502Complete.place_eq_inf_or_fin` | public | theorem | PCQ | [L499](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L499) |
| `W502Complete.place_eq_inf_or_fin._proof_1_1` | public | theorem | PQ | generated |
| `W502Complete.place_eq_inf_or_fin._proof_1_2` | public | theorem | PCQ | generated |
| `W502Complete.linFactor` | private | definition | PCQ | [L600](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L600) |
| `W502Complete.linFactor_placeInf` | private | theorem | PCQ | [L607](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L607) |
| `W502Complete.linFactor_placeFin` | private | theorem | PCQ | [L614](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L614) |
| `W502Complete.linFactor_ne_zero` | private | theorem | PCQ | [L622](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L622) |
| `W502Complete.divMul` | private | definition | PCQ | [L631](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L631) |
| `W502Complete.divMul_ne_zero` | private | theorem | PCQ | [L634](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L634) |
| `W502Complete.placeFin_divMul` | private | theorem | PCQ | [L642](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L642) |
| `W502Complete.placeFin_divMul._simp_1_1` | private | theorem | PQ | generated |
| `W502Complete.placeInf_divMul` | private | theorem | PCQ | [L672](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L672) |
| `W502Complete.placeInf_divMul._simp_1_1` | private | theorem | PQ | generated |
| `W502Complete.integral_at_all_finite_iff_denom_eq_one` | private | theorem | PCQ | [L714](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L714) |
| `W502Complete.integral_at_all_finite_iff_denom_eq_one._simp_1_2` | private | theorem | PQ | generated |
| `W502Complete.riemannRochSubmodule` | private | definition | PCQ | [L757](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L757) |
| `W502Complete.riemannRochSubmodule._proof_1` | private | theorem | PCQ | generated |
| `W502Complete.riemannRochSubmodule._proof_2` | private | theorem | PCQ | generated |
| `W502Complete.riemannRochSubmodule._proof_3` | private | theorem | PCQ | generated |
| `W502Complete.mem_riemannRochSubmodule_iff` | private | theorem | PCQ | [L771](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L771) |
| `W502Complete.mem_riemannRochSubmodule_iff._proof_1_3` | private | theorem | PCQ | generated |
| `W502Complete.mem_riemannRochSubmodule_iff._simp_1_1` | private | theorem | Q | generated |
| `W502Complete.mem_riemannRochSubmodule_iff._simp_1_2` | private | theorem | PCQ | generated |
| `W502Complete.ratFunc_genus_zero` | public | theorem | PCQ | [L798](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L798) |
| `W502Complete.ratFunc_genus_zero._proof_1_1` | public | theorem | PCQ | generated |
| `W502Complete.ratFunc_genus_zero._proof_1_2` | public | theorem | PCQ | generated |
| `W502Complete.ratFunc_genus_zero._proof_1_3` | public | theorem | PCQ | generated |
| `W502Complete.ratFunc_pole_encard_three` | public | theorem | PCQ | [L885](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L885) |
| `W502Complete.ratFunc_pole_encard_three._proof_1_1` | public | theorem | PQ | generated |
| `W502Complete.ratFunc_pole_encard_three._simp_1_2` | public | theorem | PCQ | generated |
| `W502Complete.transcendental_ratFunc_X` | public | theorem | PCQ | [L957](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L957) |
| `W502Complete.adjoin_ratFunc_X_y_eq_top` | public | theorem | PCQ | [L976](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L976) |
| `W502Complete.adjoin_ratFunc_X_y_eq_top._simp_1_1` | public | theorem | PCQ | generated |
| `W502Complete.cubic_type_zero_three` | public | theorem | PCQ | [L1001](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1001) |
| `W502Complete.finite_bad_places` | public | theorem | PCQ | [L1022](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1022) |
| `W502Complete.exists_support_finset` | public | theorem | PCQ | [L1051](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1051) |
| `W502Complete.exists_support_finset._simp_1_1` | public | theorem | PCQ | generated |
| `W502Complete.exists_support_finset._simp_1_2` | public | theorem | P | generated |
| `W502Complete.height_agree` | public | theorem | PCQ | [L1083](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1083) |
| `W502Complete.siegel_of_statement` | public | theorem | PCQ | [L1087](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1087) |
| `W502Complete.pointwise_of_factor_bound` | public | theorem | PCQ | [L1092](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1092) |
| `effectiveMordellSharp_implies_uniform_fixed_slope_abc` | public | theorem | PCQ | [L1104](../lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean#L1104) |

</details>

## Wiki validation

`python3 wiki/tools/submit_inbox.py` published exactly one entry for this audit, `20261210-040257_gate-b-audit-4_w4ld1-w502_e52a.md`, SHA-256 `c4351d2244db905daeaab9058469ed9b192364b11e448aef39c9eaa4e200406b`. Its source links are repository-relative. `uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited **0**. All nine attack checks, the arithmetic framework and the B13 SymPy certificate passed. The validation snapshot covered 19 pages and 41 Lean inventory rows, with zero broken internal links.

