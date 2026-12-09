# Gate-B Lean 4.34.1 audit 5

**PASS. All ten exported theorems are eligible for `[lean-direct]` at commit `125b303dda6829917bdc926871ece12187e913e1`.** The relative abc statement implies all three conjuncts of the field statement. Both transfers to positive coprime natural triples use the larger field-derived constant. Each of the two proposed direct comparisons with the archived rational constant goes strictly the other way for every natural index. [Five abc exports](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L972-L1115) · [Gate-B criteria](../../tools/spec_integrity_checklist.md#L28-L40)

## Pinned build and kernel replay

The 1,236-line target had SHA-256 `01701ad6f0bb61cdb85a47b19c1106c2a65907dd4b28ed71edfab73c0ac8a405` before and after the audit. Its Git blob is `c869206a4a5e013ef147f28dd0662af226f6a1c3`. The checkout advanced during the run. I compared the target, eight archive sources, toolkit, checklist and both wiki tools directly with their blobs at the specified commit. The compiler's target copy and all eight compiler input copies also matched byte for byte. [Direct imports](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1-L8) · *Toolkit source-copy and compile path* *(private archive)*

| Check | Exit | Errors | Warnings | Seconds |
|---|---:|---:|---:|---:|
| Unchanged target via `lean_4341_toolkit.py compile` | 0 | 0 | 0 | 6.770 |
| Toolkit `#print axioms`, all ten distinct exports | 0 | 0 | 0 | 3.732 |
| `leanchecker -v DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues` | 0 | 0 | 0 | 5.348 |
| Ten independent exact-type checks | 0 | 0 | 0 | 6.038 |
| Serialized declaration inventory, axioms and control samples | 0 | 0 | 0 | 24.504 |
| Archive hypotheses, counterexamples and numerical guards | 0 | 0 | 0 | 26.245 |
| Explicit quadratic packing witness and zero-polynomial control | 0 | 0 | 0 | 4.232 |

The compiler identified itself as Lean 4.34.1, release commit `5045d0056413266e57c625dcd7c365b10e377c52`. The Mathlib checkout, package-closure manifest and kernel-cache dependency lock agreed on `d13f23b723b8a846827a245b89c10fc7d3f11612`, the requested Mathlib pin. I checked SHA-256 and size against the build receipt for **44,540 artifacts across 8,908 modules** in the eight allowed packages, including 8,530 Mathlib modules. All matched. This covered each recorded public, private and server `.olean`, `.ir` and `.ir.sig`. The freshly compiled target object was 2,146,912 bytes, SHA-256 `e032da50b911a57c26d0b98333130d596c9e88c8cdc10405568b28179fa4c467`. The pinned checker printed `replaying DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues` and exited successfully. Its replay scope was the target module with its pinned imports loaded. *Package allowlist* *(private archive)*

All eight archive objects were built from an empty archive cache under `/tmp/`. Each row matched the Git source, working source, actual compiler copy and toolkit source-hash stamp. The last column gives the independent positive control on the archived lowercase theorem.

| Archive source and placeholder | Source SHA-256 | `Lean.collectAxioms` contains `sorryAx` |
|---|---|---|
| [AbcInequalityRelative](../../statements_only/statements_only/AbcInequalityRelative.lean#L67-L70) | `1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185` | yes |
| [AbcInequalityFields](../../statements_only/statements_only/AbcInequalityFields.lean#L82-L87) | `6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9` | yes |
| [AbcInequalityRationals](../../statements_only/statements_only/AbcInequalityRationals.lean#L40-L49) | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` | yes |
| [ClassGroupsAndFields](../../statements_only/statements_only/ClassGroupsAndFields.lean#L131-L140) | `f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af` | yes |
| [SerreUniformityQuestion](../../statements_only/statements_only/SerreUniformityQuestion.lean#L101-L111) | `3b3654d52d7d8096451c355c56aec2aa982cf050ce5f8dd8384aad0d6473f8cc` | yes |
| [PolynomialValues](../../statements_only/statements_only/PolynomialValues.lean#L47-L56) | `d354dfbd3fbecd32f074da5291bb9b642f463c50a55f3ad24ce0c7504d61107a` | yes |
| [FueterPolyaConjecture](../../statements_only/statements_only/FueterPolyaConjecture.lean#L267-L282) | `6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92` | yes |
| [FueterPolyaExplicit](../../statements_only/statements_only/FueterPolyaExplicit.lean#L9-L19) | `86a32ddbafe5c734f6c135d3c512ee8f8b90f5101b6bbc52ee867118e7df6849` | yes |

## Stored declarations and dependencies

**All 107 stored declarations have zero `sorryAx`, zero custom axioms and zero dependency paths to any archived `*.statement`.** The independent driver read the serialized module's constant-name and constant-info arrays, verified their lengths, names and kernel availability, and called `Lean.collectAxioms` once per declaration. Matching the source declarations to their stored names accounted for every authored theorem and definition. The compiler also emitted 44 auxiliary declarations. *Toolkit public-theorem filter* *(private archive)*

| Stored kind | Authored public | Authored private | Generated with ordinary name | Generated with private name | Total |
|---|---:|---:|---:|---:|---:|
| Theorem | 10 | 52 | 9 | 31 | 102 |
| Definition | 0 | 1 | 2 | 2 | 5 |
| **Total** | **10** | **53** | **11** | **33** | **107** |

The exact axiom sets were empty for 3 declarations, `{propext}` for 15, `{propext, Quot.sound}` for 29 and `{propext, Classical.choice, Quot.sound}` for 60. Each of the ten named exports had the last set in both the toolkit transcript and the independent inventory. The only authored definition builds the actual height-one prime of the ring of integers of ℚ from a natural prime. The bundle introduces no custom predicate or structure. [Prime-ideal construction](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L189-L225)

I extracted constants from types **and bodies**, including opaque bodies, for the 107 target declarations and every one of the 182 declarations in the eight archives. A graph search from each individual target checked all 41 forbidden archive endpoint names. The serialized import headers confirmed that each archive imports only Mathlib and implicit Init entries. An edge into this earlier pinned package tree therefore cannot lead back to an archive. All eight lowercase controls had precisely the three standard axioms plus `sorryAx`. A scratch direct use and a second use through an intermediate theorem each reached `AbcInequalityFields.statement` and each acquired `sorryAx`. The second theorem's immediate dependencies contained only the intermediate proof and the uppercase proposition.

## Exact types and mathematical substance

One independent scratch module assigned each **unapplied** exported constant to a separately written type using the archive declarations. A second check compared the two stored type expressions up to bound-variable names, checked the outer binder annotations and checked the universe parameter lists. All ten comparisons passed. All ten lists of universe parameters were empty. The full ten Lean signatures appear in the reproducibility appendix.

Write $T_0(x)=x$ and $T_{h+1}(x)=2^{T_h(x)}$. For the abc rows let $r=12n+90$, $m=2^{16}(n+2)$ and $\varepsilon=1/(n+1)$ in ℝ. The natural archive uses $T_3(r)$. The field and rational tower functions occupy different archive namespaces and satisfy the same recursion. [Rational inequality and constant](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L40) · [Field tower](../../statements_only/statements_only/AbcInequalityFields.lean#L29-L35) · [Equality of the tower functions](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L67-L75)

| Export | What the kernel-checked type and proof establish | Gate B |
|---|---|---|
| `abcRelative_implies_abcFields_full` | `AbcInequalityRelative.Statement → AbcInequalityFields.Statement`. Base change from ℚ gives the sharp fixed-degree clause. Positive field degree allows its constant to be enlarged for the all-degrees clause. The relative slope-one clause and nonnegative discriminant term supply the bounded-degree clause. Scratch also required the three named field conjuncts explicitly. [Relative fixed degree](../../statements_only/statements_only/AbcInequalityRelative.lean#L25-L36) · [Slope-one premise](../../statements_only/statements_only/AbcInequalityRelative.lean#L52-L68) · [Three-conjunct target](../../statements_only/statements_only/AbcInequalityFields.lean#L82-L85) · [Proof](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L972-L992) | PASS |
| `abcFields_exp_tower2_gt_abcRationals_tower3` | For every $n:\mathbb N$, $T_3(r)<\exp(T_2(m))$ in ℝ. The field constant comes from `Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree`. Its discriminant-and-rank multiplier equals one over ℚ. Strictness follows from $r<m$ and $\log 2\le1$. [Field clause](../../statements_only/statements_only/AbcInequalityFields.lean#L74-L78) · [Strict comparison](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L994-L1031) · [Multiplier over ℚ](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1085-L1091) | PASS |
| `abcFields_sharpFixed_exp_gt_abcRationals_tower3` | For every $n:\mathbb N$, $T_3(r)<\exp(T_2((4!)^{160}(n+2)^2))$. This is the distinct `Arithmetic.FixedDegree.SharpInequalityFixedDegree` constant at $d=1$. The proof uses $12n+90<24(n+4)\le(4!)^{160}(n+2)^2$, including $n=0$. [Sharp fixed-degree clause](../../statements_only/statements_only/AbcInequalityFields.lean#L64-L69) · [Strict comparison](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1033-L1047) | PASS |
| `abcFields_implies_abcRationals_at_fieldTower` | `AbcInequalityFields.Statement` gives `NaturalInequalityAt` at $\varepsilon$ and $T_3(m+1)$ for every $n$. For $a,b>0$, $\gcd(a,b)=1$, $a+b=c$, the proof sets $x=c/a$. Its normalized height is $\log c$. The finite places of $x$ or $x-1$ with valuation different from one give exactly the primes of $abc$, so its log radical is $\log\operatorname{rad}(abc)$. Exponentiation and $\exp(T_2(m))\le T_3(m+1)$ finish the transfer. [Prime support and finite sum](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L351-L440) · [Constant bound](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L486-L515) · [Transfer](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1051-L1108) | PASS |
| `abcRelative_implies_abcRationals_at_fieldTower` | `AbcInequalityRelative.Statement` gives the same $\forall n$ inequality at $T_3(m+1)$. The proof composes the preceding field transfer with the full relative-to-field theorem. The source stays an explicit hypothesis. [Composition](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1110-L1115) | PASS |
| `classGroups_fiveExponentials_implies_sixExponentials` | `CountsFiveExponentials → countsSixExponentials`. All five clauses survive, including finiteness for all four counting sets and the class-group torsion bound. Under $d\le g$ the first four constants are bounded by $T_6((g+2)^{27})$. Torsion uses $k=(d+1)\ell\le(g+1)g$, with $d$ the actual field degree and $0<\ell\le g$. [Five target families](../../statements_only/statements_only/ClassGroupsAndFields.lean#L53-L68) · [Five-fold source constant](../../statements_only/statements_only/ClassGroupsAndFields.lean#L126-L138) · [Constant and finiteness](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L544-L596) · [All five deductions](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1119-L1156) | PASS |
| `serre_largeImageAbove_implies_strongUniformity` | `LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity`. For $d=[F:\mathbb Q]\ge1$ the proof establishes $T_3(20)d^4\le T_3(360d^2+13)$. The target retains $W.\Delta\ne0$, the non-CM condition, primality and the strict bound on $p$. For $p\nmid\operatorname{disc}F$ it transports the full GL action. For $p\mid\operatorname{disc}F$ it transports determinant-one matrices through SL. In each branch the same injective map covers all $p$-torsion and witnesses the required action for every permitted matrix. [Image predicates](../../statements_only/statements_only/SerreUniformityQuestion.lean#L25-L35) · [Exact target](../../statements_only/statements_only/SerreUniformityQuestion.lean#L47-L57) · [Exact premise](../../statements_only/statements_only/SerreUniformityQuestion.lean#L100-L109) · [Two branches](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1160-L1179) | PASS |
| `polynomialValues_implies_firstQuadrant_degreeTwo` | Under `PolynomialValues.Statement`, every binary **real** polynomial bijective from the nonnegative **integer** lattice quadrant onto the real casts of **all naturals** has total degree exactly two. The angle interval is closed. The proof handles zero radius and both axes before specializing `AnySector.DegreeTwo` at $0,\pi/2$. [Sector and archive projection](../../statements_only/statements_only/PolynomialValues.lean#L35-L54) · [Sector equality](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L639-L675) · [Exact specialization](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1183-L1202) | PASS |
| `fueterPolyaExplicit_threshold_lt_conjecture_threshold` | Unconditionally $T_6(421)<24+2C$, with $C$ the actual `Arithmetic.Deduction.RationalValues.termsConst`. The symbolic proof establishes $T_6(421)\le T_9(4)<C$ by exhibiting an input to `constantZero` through the archived `kappa` definitions. [Definition of the target constant](../../statements_only/statements_only/FueterPolyaConjecture.lean#L249-L263) · [Input to constantZero](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L863-L902) · [Nine-tower lower bound](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L951-L963) · [Strict export](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1206-L1224) | PASS |
| `fueterPolyaExplicit_implies_conjecture_ratInjective` | `FueterPolyaExplicit.Statement → RatInjective (24 + 2 * termsConst)`. For odd $n$ with $24+2C<n$, strict comparison supplies the source guard $T_6(421)\le n$. Both sides assert injectivity of $(x,y)\mapsto x^n+3y^n$ on $\mathbb Q^2$. The destination is precisely the rational injectivity conjunct. [Source guard](../../statements_only/statements_only/FueterPolyaExplicit.lean#L9-L17) · [Target map](../../statements_only/statements_only/FueterPolyaConjecture.lean#L34-L40) · [Position in full statement](../../statements_only/statements_only/FueterPolyaConjecture.lean#L267-L280) · [Transfer](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1226-L1234) | PASS |

## Attempts to break the statements

- **abc.** The independent probes instantiated both transfers at $(a,b,c)=(8,1,9)$, checked all guards and the rational specialization $x=9/8$, and proved $\operatorname{rad}(72)=6$. Setting the multiplicative constant to zero contradicts this triple for every real $\varepsilon$. The probes refuted both reversed weak constant comparisons for every $n$ and independently proved $T_3(r)<T_3(m+1)$. This identifies the precise obstruction to direct constant weakening at fixed $n$. A general implication to the sharper rational archive statement remains a separate question. [Coprime-triple quantifiers](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L18) · [Archived threshold](../../statements_only/statements_only/AbcInequalityRationals.lean#L38-L47)
- **Counting and image guards.** The bottom intermediate field of the algebraic closure of ℚ lies in its own degree and discriminant counting set. A proposed zero discriminant-multiplicity bound forces the cardinality of that nonempty finite set to be zero. The empty degree-zero counting cases therefore do not exhaust the implication. For every natural threshold there is a prime above it that does not divide the discriminant of ℚ. At every prime the zero homomorphism on $(\mathbb Z/p)^2$ fails injectivity. These tests address the local counting, prime and basis guards. The global counting and large-image statements remain the displayed hypotheses. [Counting set and cardinality](../../statements_only/statements_only/ClassGroupsAndFields.lean#L26-L34) · [Torsion and action witnesses](../../statements_only/statements_only/SerreUniformityQuestion.lean#L29-L35)
- **Quadrant.** A separate Lean proof constructs $f(x,y)=(x+y)(x+y+1)/2+y$ and proves the exact `Set.BijOn` premise without using `PolynomialValues.Statement`. On a diagonal of sum $s$, the outputs run from $s(s+1)/2$ through $s(s+1)/2+s$. Distinct diagonals are disjoint, and induction supplies a preimage for every natural. The zero polynomial fails surjectivity at one. Independent sector tests include $(0,0),(1,0),(0,1)$ and exclude $(-1,1)$. [Archive domain and codomain](../../statements_only/statements_only/PolynomialValues.lean#L38-L43) · [Witness type](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1183-L1188)
- **Rational injectivity.** $24+2C+1$ is odd and is the first admissible exponent above the target threshold. Scratch instantiated the transfer there. At $n=1$, $(3,0)$ and $(0,1)$ collide. At every even exponent, $(-1,0)$ and $(1,0)$ collide. The threshold and parity restrictions both have mathematical content. [Rational injectivity](../../statements_only/statements_only/FueterPolyaConjecture.lean#L37-L40) · [Explicit assumption](../../statements_only/statements_only/FueterPolyaExplicit.lean#L9-L17)

No hidden vacuous hypothesis, circular use of an archived endpoint or misnamed constant surfaced in any of the ten exports. The unconditional results here are the two abc constant comparisons and the strict rational-injectivity threshold comparison. The seven remaining exports prove implications with explicit archive premises. The first-quadrant result stops at degree two. The numerical result strengthens the weak threshold already recorded in B96. [Existing relative abc and threshold entries](../../wiki/pages/10-verified-building-blocks.md#L619-L627)

## Wiki submission and validation

The submission helper published exactly one entry, `20261210-042755_gate-b-audit-5_eight-archive-arrows_e8ab.md`, SHA-256 `ac17cd96f8217560f27de0501864a6c7e88ec40d7165415048cf9d4303a00bdc`. Its contributor is a task role and all source links are repository-relative. The published bytes matched the submission.

`uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited **0**. All nine attack checks, the arithmetic framework and the B13 SymPy certificate passed. The validation snapshot contained 19 pages, 41 Lean inventory rows, 50 matched ledger/archive pairs and seven pending entries, with zero broken internal links and no curator lock. [Wiki validator](../../wiki/tools/validate_wiki.py#L152-L181)

## Reproducing the audit

The following commands use the repository root, the pinned toolchain available to the toolkit and a fresh directory under `/tmp/`. The five appendix blocks are complete files. The graph check treats unknown external nodes as leaves only after checking the import order for every archive. The target compilation, kernel replay and four successful Lean probes above were run independently of the author.

<details>
<summary>Build, replay and extract the independent probes</summary>

```sh
set -eu
audit_root=$(mktemp -d /tmp/gateb5-replay.XXXXXXXX)
report=attacks/wave-05/gateb_lean_audit_abc_classgroups_serre_astra.md
module=DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues
target=attacks/lean_direct/$module.lean
pin=125b303dda6829917bdc926871ece12187e913e1
git show "$pin:$target" | cmp - "$target"
for arch in $(sed -n 's/^import //p' "$target"); do
  file="statements_only/statements_only/$arch.lean"
  git show "$pin:$file" | cmp - "$file"
done

export TMPDIR="$audit_root" LEAN4341_WORK_DIR="$audit_root/cache" PYTHONDONTWRITEBYTECODE=1
lean_bin=$(python3 -B -c 'import runpy; print(runpy.run_path("tools/lean_4341_toolkit.py")["DEFAULT_LEAN_BIN"])')
export PATH="$(dirname "$lean_bin"):$PATH"
lean --version
python3 tools/lean_4341_toolkit.py compile "$target" --out-dir "$audit_root/build"
export LEAN_PATH="$audit_root/build/lib:$audit_root/cache/lib:$audit_root/cache/pinned-deps"

python3 -B - "$report" "$audit_root" <<'PY'
from pathlib import Path
import re, sys
report, dest = map(Path, sys.argv[1:])
pat = r"^### (Exact\.lean|Stored\.lean|Vacuity\.lean|Pairing\.lean|Paths\.py)\n\n```(?:lean|python)\n(.*?)^```$"
blocks = dict(re.findall(pat, report.read_text(), re.M | re.S))
assert len(blocks) == 5
for name, content in blocks.items():
    (dest / name).write_text(content)
PY
(
  cd "$audit_root"
  leanchecker -v "$module"
  lean -j2 Exact.lean
  lean -j2 Stored.lean > stored.log
  lean -j2 Vacuity.lean
  lean -j2 Pairing.lean
)
python3 -B "$audit_root/Paths.py" "$audit_root"
```

</details>

<details>
<summary>Exact.lean</summary>

### Exact.lean

```lean
import DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GateBFiveLock

open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants
open FueterPolyaConjecture.Arithmetic.Deduction.RationalValues

theorem check01 : AbcInequalityRelative.Statement → AbcInequalityFields.Statement :=
  @abcRelative_implies_abcFields_full

theorem check02 : ∀ k : ℕ,
    (AbcInequalityRationals.AbcStatement.tower 3 (12 * k + 90) : ℝ) <
      Real.exp (AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (k + 2)) : ℝ) :=
  @abcFields_exp_tower2_gt_abcRationals_tower3

theorem check03 : ∀ k : ℕ,
    (AbcInequalityRationals.AbcStatement.tower 3 (12 * k + 90) : ℝ) <
      Real.exp ((2 ^ 2 ^ (Nat.factorial (1 + 3) ^ 160 * (k + 2) ^ 2) : ℕ) : ℝ) :=
  @abcFields_sharpFixed_exp_gt_abcRationals_tower3

theorem check04 : AbcInequalityFields.Statement → ∀ k : ℕ,
    AbcInequalityRationals.AbcStatement.NaturalInequalityAt (1 / (k + 1))
      (AbcInequalityRationals.AbcStatement.tower 3 (2 ^ 16 * (k + 2) + 1) : ℕ) :=
  @abcFields_implies_abcRationals_at_fieldTower

theorem check05 : AbcInequalityRelative.Statement → ∀ k : ℕ,
    AbcInequalityRationals.AbcStatement.NaturalInequalityAt (1 / (k + 1))
      (AbcInequalityRationals.AbcStatement.tower 3 (2 ^ 16 * (k + 2) + 1) : ℕ) :=
  @abcRelative_implies_abcRationals_at_fieldTower

theorem check06 : CountsFiveExponentials → countsSixExponentials :=
  @classGroups_fiveExponentials_implies_sixExponentials

theorem check07 : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) →
    SerreUniformityQuestion.StrongUniformity :=
  @serre_largeImageAbove_implies_strongUniformity

theorem check08 : PolynomialValues.Statement → ∀ p : MvPolynomial (Fin 2) ℝ,
    Set.BijOn (fun u : ℤ × ℤ => MvPolynomial.eval ![(u.1 : ℝ), (u.2 : ℝ)] p)
      {u : ℤ × ℤ | 0 ≤ u.1 ∧ 0 ≤ u.2} (Set.range (Nat.cast : ℕ → ℝ)) →
      p.totalDegree = 2 :=
  @polynomialValues_implies_firstQuadrant_degreeTwo

theorem check09 : (fun k : ℕ => 2 ^ k)^[6] 421 < 24 + 2 * termsConst :=
  @fueterPolyaExplicit_threshold_lt_conjecture_threshold

theorem check10 : FueterPolyaExplicit.Statement → RatInjective (24 + 2 * termsConst) :=
  @fueterPolyaExplicit_implies_conjecture_ratInjective

open Lean Elab Command

private def topBinderInfos : Expr → List BinderInfo
  | .forallE _ _ e b => b :: topBinderInfos e
  | _ => []

run_cmd
  let env ← getEnv
  for (a, b) in #[ (`abcRelative_implies_abcFields_full, `GateBFiveLock.check01),
      (`abcFields_exp_tower2_gt_abcRationals_tower3, `GateBFiveLock.check02),
      (`abcFields_sharpFixed_exp_gt_abcRationals_tower3, `GateBFiveLock.check03),
      (`abcFields_implies_abcRationals_at_fieldTower, `GateBFiveLock.check04),
      (`abcRelative_implies_abcRationals_at_fieldTower, `GateBFiveLock.check05),
      (`classGroups_fiveExponentials_implies_sixExponentials, `GateBFiveLock.check06),
      (`serre_largeImageAbove_implies_strongUniformity, `GateBFiveLock.check07),
      (`polynomialValues_implies_firstQuadrant_degreeTwo, `GateBFiveLock.check08),
      (`fueterPolyaExplicit_threshold_lt_conjecture_threshold, `GateBFiveLock.check09),
      (`fueterPolyaExplicit_implies_conjecture_ratInjective, `GateBFiveLock.check10) ] do
    let some c := env.find? a | throwError "missing target {a}"
    let some e := env.find? b | throwError "missing expectation {b}"
    unless c.type == e.type && topBinderInfos c.type == topBinderInfos e.type &&
        c.levelParams == e.levelParams && c.levelParams.isEmpty do
      throwError "stored type mismatch at {a}"
    IO.println s!"EXACT\t{a}\t{(topBinderInfos c.type).length}\t{c.levelParams.length}"

end GateBFiveLock
```

</details>

<details>
<summary>Stored.lean</summary>

### Stored.lean

```lean
import DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues
import Lean.Util.CollectAxioms

open Lean Elab Command

namespace AuditControlOnly

theorem direct : AbcInequalityFields.Statement := AbcInequalityFields.statement
theorem indirect : AbcInequalityFields.Statement := direct

end AuditControlOnly

private def auditKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def auditNames (xs : Array Name) : String :=
  String.intercalate "|" ((xs.qsort Name.lt).toList.map toString)

run_cmd
  let target := `DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues
  let archive := #[`AbcInequalityRelative, `AbcInequalityFields, `AbcInequalityRationals,
    `ClassGroupsAndFields, `SerreUniformityQuestion, `PolynomialValues, `FueterPolyaConjecture,
    `FueterPolyaExplicit]
  let env := (← getEnv).setExporting false
  let std := #[`propext, `Classical.choice, `Quot.sound]
  for mod in #[target] ++ archive do
    let file ← findOLean mod
    let mut paths := #[file]
    for level in #[OLeanLevel.server, OLeanLevel.private] do
      let path := level.adjustFileName file
      if ← path.pathExists then paths := paths.push path
    let parts ← readModuleDataParts paths
    let some (data, _) := parts.back? | throwError "empty serialized object {mod}"
    let some (first, _) := parts[0]? | throwError "missing public data in {mod}"
    if data.constNames.isEmpty || data.constNames.size != data.constants.size then
      throwError "incomplete serialized inventory for {mod}"
    let imports := (first.imports.map (·.module))
    IO.println s!"MODULE\t{mod}\t{paths.size}\t{data.constants.size}\t{auditNames imports}"
    for n in data.constNames, c in data.constants do
      unless n == c.name && (env.find? n).isSome do
        throwError "missing kernel declaration {n}"
      let axs ← collectAxioms n
      if mod == target && (axs.any fun a => !std.contains a) then
        throwError "unapproved axiom at {n}: {axs}"
      let deps := c.getUsedConstantsAsSet.toArray
      let owner := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
      IO.println s!"NODE\t{mod}\t{n}\t{auditKind c}\t{isPrivateName n}\t{auditNames axs}\t{auditNames deps}\t{owner.getD .anonymous}"
  for m in archive do
    let name := m ++ `statement
    unless (env.find? name).isSome do throwError "missing control {name}"
    let axs ← collectAxioms name
    unless axs.contains `sorryAx do throwError "positive control undetected at {name}"
    IO.println s!"POSITIVE\t{name}\t{auditNames axs}"
  for n in #[`AuditControlOnly.direct, `AuditControlOnly.indirect] do
    let some c := env.find? n | throwError "missing bridge control {n}"
    let axs ← collectAxioms n
    unless axs.contains `sorryAx do throwError "missed contamination at {n}"
    IO.println s!"SPIKE\t{n}\t{auditNames axs}\t{auditNames c.getUsedConstantsAsSet.toArray}"
```

</details>

<details>
<summary>Vacuity.lean</summary>

### Vacuity.lean

```lean
import DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues

noncomputable section
open NumberField
open ClassGroupsAndFields.CountingFields
open FueterPolyaConjecture.Arithmetic.Deduction.RationalValues
open PolynomialValues.Arithmetic.Deduction.AnySector

namespace GateBVacuity

theorem allThree : AbcInequalityRelative.Statement →
    AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees ∧
    AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
    AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree :=
  @abcRelative_implies_abcFields_full

theorem rationalGuards : Module.finrank ℚ ℚ = 1 ∧ (9 / 8 : ℚ) ≠ 0 ∧ (9 / 8 : ℚ) ≠ 1 ∧
    (8 : ℕ).Coprime 1 ∧ (8 : ℕ) + 1 = 9 ∧ 0 < (8 : ℕ) ∧ 0 < (1 : ℕ) := by
  norm_num
theorem radicalWitness : AbcInequalityRationals.AbcStatement.naturalRadical (8 * 1 * 9) = 6 := by
  unfold AbcInequalityRationals.AbcStatement.naturalRadical
  rw [show 8 * 1 * 9 = (2:ℕ)^3 * 3^2 by decide, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide : 3 ≠ 0) Nat.prime_two,
    Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) Nat.prime_three]
  norm_num

theorem zeroABC (ε : ℝ) : ¬ AbcInequalityRationals.AbcStatement.NaturalInequalityAt ε 0 := by
  intro h
  have bad := h 8 1 9 (by decide) (by decide) (by decide) (by decide)
  norm_num at bad

theorem bothReversalsFail (n : ℕ) :
    (¬ Real.exp (AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (n + 2)) : ℝ) ≤
        (AbcInequalityRationals.AbcStatement.tower 3 (12 * n + 90) : ℝ)) ∧
    (¬ Real.exp ((2 ^ 2 ^ (Nat.factorial (1 + 3) ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) ≤
        (AbcInequalityRationals.AbcStatement.tower 3 (12 * n + 90) : ℝ)) :=
  ⟨not_le_of_gt (abcFields_exp_tower2_gt_abcRationals_tower3 n),
   not_le_of_gt (abcFields_sharpFixed_exp_gt_abcRationals_tower3 n)⟩

theorem paddingLarger (n : ℕ) :
    AbcInequalityRationals.AbcStatement.tower 3 (12*n+90) <
      AbcInequalityRationals.AbcStatement.tower 3 (2^16*(n+2)+1) := by
  change 2 ^ 2 ^ 2 ^ (12*n+90) < 2 ^ 2 ^ 2 ^ (2^16*(n+2)+1)
  repeat' apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  have h : (2 : ℕ) ^ 16 = 65536 := by decide
  omega

theorem concreteTriple (h : AbcInequalityFields.Statement) (n : ℕ) :
    (9 : ℝ) ≤ (AbcInequalityRationals.AbcStatement.tower 3 (2 ^ 16 * (n + 2) + 1) : ℝ)
       * (6 : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by
  have H := abcFields_implies_abcRationals_at_fieldTower h n 8 1 9
    (by decide) (by decide) (by decide) (by decide)
  simpa only [radicalWitness, Nat.cast_ofNat] using H

theorem relativeTriple (h : AbcInequalityRelative.Statement) (n : ℕ) :
    (9 : ℝ) ≤ (AbcInequalityRationals.AbcStatement.tower 3 (2 ^ 16 * (n + 2) + 1) : ℝ)
       * (6 : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by
  have H := abcRelative_implies_abcRationals_at_fieldTower h n 8 1 9
    (by decide) (by decide) (by decide) (by decide)
  simpa only [radicalWitness, Nat.cast_ofNat] using H

theorem countingZeroFails : ¬ DiscriminantMultiplicityWith (fun _ => 0) := by
  intro h
  let K : Subfields := ⟨⊥, inferInstance⟩
  let : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2
  let d := Module.finrank ℚ K.1
  let D := (NumberField.discr K.1).natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K.1)
  have H := h d d le_rfl D hD
  obtain ⟨hfin, hle⟩ := H
  have hp := (Set.ncard_pos hfin).mpr ⟨K, rfl, rfl⟩
  rw [Nat.cast_zero, zero_mul] at hle
  exact (not_le_of_gt (Nat.cast_pos.mpr hp)) hle

theorem primesAbove (B : ℕ) : ∃ p : ℕ, B < p ∧ p.Prime ∧ ¬ (p : ℤ) ∣ NumberField.discr ℚ := by
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (B + 1)
  refine ⟨p, by omega, hp, ?_⟩
  rw [Rat.numberField_discr]
  intro hd
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (show (p:ℤ) ∣ ((1:ℕ):ℤ) from hd))

theorem noZeroBasis (p : ℕ) (hp : p.Prime) (A : Type) [AddCommGroup A] :
    ¬Function.Injective (0 : (Fin 2 → ZMod p) →+ A) := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  have he : (0 : Fin 2 → ZMod p) = 1 := h (by simp)
  exact zero_ne_one he

theorem sectorAxes :
    ((0, 0) : ℝ × ℝ) ∈ sector 0 (Real.pi / 2) ∧
    ((1, 0) : ℝ × ℝ) ∈ sector 0 (Real.pi / 2) ∧
    ((0, 1) : ℝ × ℝ) ∈ sector 0 (Real.pi / 2) ∧
    ((-1, 1) : ℝ × ℝ) ∉ sector 0 (Real.pi / 2) := by
  refine ⟨⟨0, 0, le_rfl, le_rfl, by positivity, by simp⟩,
          ⟨1, 0, by norm_num, le_rfl, by positivity, by simp⟩,
          ⟨1, Real.pi / 2, by norm_num, by positivity, le_rfl, by simp⟩, ?_⟩
  rintro ⟨r, θ, hr, hlow, hhigh, hxy⟩
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhigh⟩
  have hx := congrArg Prod.fst hxy
  change -1 = r * Real.cos θ at hx
  linarith [mul_nonneg hr hcos]

theorem thresholdPopulated (C : ℕ) : Odd (24 + 2 * C + 1) ∧ 24 + 2 * C < 24 + 2 * C + 1 :=
  ⟨⟨12 + C, by omega⟩, Nat.lt_succ_self _⟩

theorem firstAllowedOdd (h : FueterPolyaExplicit.Statement) :
    Function.Injective (fun z : ℚ × ℚ => z.1 ^ (24+2*termsConst+1) + 3*z.2 ^ (24+2*termsConst+1)) :=
  fueterPolyaExplicit_implies_conjecture_ratInjective h _ (thresholdPopulated termsConst).1
    (thresholdPopulated termsConst).2

theorem lowOddCollision : ¬ Function.Injective (fun z : ℚ × ℚ => z.1 ^ (1:ℕ) + 3*z.2 ^ (1:ℕ)) := by
  intro h
  have he : ((3,0):ℚ × ℚ) = (0,1) := h (by norm_num)
  norm_num at he

theorem evenCollision (k : ℕ) : ¬ Function.Injective (fun z : ℚ × ℚ => z.1 ^ (2*k) + 3*z.2 ^ (2*k)) := by
  intro h
  have he : ((-1,0):ℚ × ℚ) = (1,0) := h (by simp [pow_mul])
  norm_num at he

end GateBVacuity
```

</details>

<details>
<summary>Pairing.lean</summary>

### Pairing.lean

```lean
import DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues

noncomputable section
open MvPolynomial

namespace IndependentPairing

def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + n + 1

theorem twiceTri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * (tri n + n + 1) = (n + 1) * (n + 1 + 1)
    nlinarith

theorem triMono : Monotone tri := monotone_nat_of_le_succ fun n => by
  change tri n ≤ tri n + n + 1
  omega

theorem ordered {a b c d : ℕ} (h : a + b < c + d) :
    tri (a + b) + b < tri (c + d) + d := by
  have hs := triMono (Nat.succ_le_of_lt h)
  change tri (a + b) + (a + b) + 1 ≤ tri (c + d) at hs
  omega

theorem uniqueCode {a b c d : ℕ} (h : tri (a + b) + b = tri (c + d) + d) :
    a = c ∧ b = d := by
  have hs : a + b = c + d := by
    rcases lt_trichotomy (a + b) (c + d) with hl | he | hg
    · exact False.elim ((ne_of_lt (ordered hl)) h)
    · exact he
    · exact False.elim ((ne_of_lt (ordered hg)) h.symm)
  rw [hs] at h
  omega

theorem everyCode (n : ℕ) : ∃ a b : ℕ, tri (a + b) + b = n := by
  induction n with
  | zero => exact ⟨0, 0, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, h⟩ := ih
    cases a with
    | zero =>
      refine ⟨b + 1, 0, ?_⟩
      simpa [tri] using congrArg Nat.succ h
    | succ a =>
      refine ⟨a, b + 1, ?_⟩
      simp only [Nat.succ_add, Nat.add_succ] at h ⊢
      omega

def packing : MvPolynomial (Fin 2) ℝ :=
  C (1 / 2 : ℝ) * (X 0 + X 1) * (X 0 + X 1 + 1) + X 1

def value (z : ℤ × ℤ) : ℝ := eval ![(z.1 : ℝ), (z.2 : ℝ)] packing

theorem valueNat (a b : ℕ) : value ((a : ℤ), (b : ℤ)) = ((tri (a+b) + b : ℕ) : ℝ) := by
  have ht : (2 : ℝ) * (tri (a + b) : ℝ) = ((a : ℝ) + b) * (a + b + 1) := by
    exact_mod_cast twiceTri (a + b)
  simp [value, packing]
  nlinarith

theorem pairingWitness : Set.BijOn value {z : ℤ × ℤ | 0 ≤ z.1 ∧ 0 ≤ z.2}
    (Set.range (Nat.cast : ℕ → ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    lift a to ℕ using ha
    lift b to ℕ using hb
    exact ⟨_, (valueNat a b).symm⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩ hab
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    change 0 ≤ c at hc
    change 0 ≤ d at hd
    lift a to ℕ using ha
    lift b to ℕ using hb
    lift c to ℕ using hc
    lift d to ℕ using hd
    rw [valueNat, valueNat] at hab
    have he : tri (a+b) + b = tri (c+d) + d := by exact_mod_cast hab
    obtain ⟨rfl, rfl⟩ := uniqueCode he
    rfl
  · rintro _ ⟨n, rfl⟩
    obtain ⟨a, b, h⟩ := everyCode n
    refine ⟨((a : ℤ), (b : ℤ)), ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩, ?_⟩
    rw [valueNat, h]

example (h : PolynomialValues.Statement) : packing.totalDegree = 2 :=
  polynomialValues_implies_firstQuadrant_degreeTwo h packing pairingWitness

example : ¬ Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] (0 : MvPolynomial (Fin 2) ℝ))
    {z : ℤ × ℤ | 0 ≤ z.1 ∧ 0 ≤ z.2} (Set.range (Nat.cast : ℕ → ℝ)) := by
  intro h
  have h1 : (1 : ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) := ⟨1, by simp⟩
  obtain ⟨z, _, hz⟩ := h.2.2 h1
  simp at hz

#print axioms IndependentPairing.pairingWitness

end IndependentPairing
```

</details>

<details>
<summary>Paths.py</summary>

### Paths.py

```python
from collections import Counter
from pathlib import Path
import re
import sys

scratch = Path(sys.argv[1])
module = "DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues"
catalog = Path("statements_only/statements_only")
forbidden = {p.stem + ".statement" for p in catalog.glob("*.lean")}
standard = {"propext", "Classical.choice", "Quot.sound"}
modules, nodes, controls, spikes = {}, {}, {}, {}

def names(s):
    return set(filter(None, s.split("|")))

for line in (scratch / "stored.log").read_text().splitlines():
    kind, *r = line.split("\t")
    if kind == "MODULE":
        mod, parts, count, imports = r
        assert mod not in modules and int(parts) == 1
        modules[mod] = (int(count), names(imports))
    elif kind == "NODE":
        mod, n, decl_kind, private, axs, deps, owner = r
        assert n not in nodes and mod == owner
        nodes[n] = (mod, decl_kind, private == "true", names(axs), names(deps))
    elif kind == "POSITIVE":
        n, axs = r
        controls[n] = names(axs)
    elif kind == "SPIKE":
        n, axs, deps = r
        assert names(axs) == standard | {"sorryAx"}
        spikes[n] = names(deps)
    else:
        raise ValueError(line)

archive = set(modules) - {module}
source = Path("attacks/lean_direct") / (module + ".lean")
assert len(archive) == 8 and len(forbidden) == 41
assert archive == set(re.findall(r"^import (\w+)$", source.read_text(), re.M))
assert modules[module][1] == archive | {"Init"}
assert all(modules[m][1] == {"Init", "Mathlib"} for m in archive)
for m, (count, _) in modules.items():
    assert count == sum(v[0] == m for v in nodes.values())
assert set(controls) == {m + ".statement" for m in archive}
assert all(axs == standard | {"sorryAx"} for axs in controls.values())
assert set(spikes) == {"AuditControlOnly.direct", "AuditControlOnly.indirect"}

edges = {n: row[4] for n, row in nodes.items()} | spikes
def reached(root):
    seen, work = set(), [root]
    while work:
        n = work.pop()
        if n not in seen:
            seen.add(n)
            work.extend(edges.get(n, ()))
    return seen

candidate = {n for n, row in nodes.items() if row[0] == module}
assert len(candidate) == 107
for n in candidate:
    assert nodes[n][3] <= standard and not (reached(n) & forbidden), n
for n in spikes:
    assert reached(n) & forbidden == {"AbcInequalityFields.statement"}
assert "AbcInequalityFields.statement" not in spikes["AuditControlOnly.indirect"]

authored = set()
for privacy, decl_kind, name in re.findall(r"^(private )?(theorem|def) (\w+)", source.read_text(), re.M):
    hits = [n for n in candidate if nodes[n][2] == bool(privacy)
            and (n.rsplit(".", 1)[-1] if privacy else n) == name]
    assert len(hits) == 1
    n = hits[0]
    assert nodes[n][1] == ("definition" if decl_kind == "def" else "theorem")
    authored.add(n)
assert len(authored) == 63
print("Stored", len(candidate), "authored", len(authored), "generated", len(candidate - authored))
print("Axiom sets", Counter(tuple(sorted(nodes[n][3])) for n in candidate))
print("Archive positive controls", len(controls), "contaminated graph controls", len(spikes))
print("Forbidden endpoints reached by target declarations", 0)
```

</details>

<details>
<summary>All 107 stored declarations and their axiom sets</summary>

The private rows omit the common prefix `_private.DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.0.`. Ordinary names are shown in full. P is `propext`, C is `Classical.choice` and Q is `Quot.sound`. The empty set is ∅.

| Kernel name | Kind | Axioms | Declaration |
|---|---|---|---|
| ordinary | theorem | PCQ | `AbcInequalityRelative.AbcStatement.absoluteLogHeight.congr_simp` |
| ordinary | theorem | PCQ | `AbcInequalityRelative.AbcStatement.logarithmicRadical.congr_simp` |
| ordinary | theorem | PCQ | `abcFields_exp_tower2_gt_abcRationals_tower3` |
| ordinary | theorem | PQ | `abcFields_exp_tower2_gt_abcRationals_tower3._proof_1_1` |
| ordinary | theorem | PCQ | `abcFields_implies_abcRationals_at_fieldTower` |
| ordinary | theorem | PQ | `abcFields_implies_abcRationals_at_fieldTower._proof_1_1` |
| ordinary | theorem | PQ | `abcFields_implies_abcRationals_at_fieldTower._proof_1_2` |
| ordinary | theorem | PCQ | `abcFields_implies_abcRationals_at_fieldTower._proof_1_3` |
| ordinary | theorem | PCQ | `abcFields_implies_abcRationals_at_fieldTower._proof_1_4` |
| ordinary | theorem | PCQ | `abcFields_sharpFixed_exp_gt_abcRationals_tower3` |
| ordinary | theorem | PQ | `abcFields_sharpFixed_exp_gt_abcRationals_tower3._proof_1_1` |
| ordinary | theorem | PCQ | `abcRelative_implies_abcFields_full` |
| ordinary | theorem | PCQ | `abcRelative_implies_abcFields_full._proof_1_1` |
| ordinary | theorem | PCQ | `abcRelative_implies_abcRationals_at_fieldTower` |
| ordinary | theorem | PCQ | `classGroups_fiveExponentials_implies_sixExponentials` |
| ordinary | theorem | PCQ | `fueterPolyaExplicit_implies_conjecture_ratInjective` |
| ordinary | theorem | PCQ | `fueterPolyaExplicit_threshold_lt_conjecture_threshold` |
| ordinary | theorem | PCQ | `polynomialValues_implies_firstQuadrant_degreeTwo` |
| ordinary | definition | PCQ | `polynomialValues_implies_firstQuadrant_degreeTwo.match_1_1` |
| ordinary | definition | ∅ | `polynomialValues_implies_firstQuadrant_degreeTwo.match_1_3` |
| ordinary | theorem | PCQ | `serre_largeImageAbove_implies_strongUniformity` |
| private | theorem | PCQ | `DirectBundle5Arrow.abc_fixed_from_relative` |
| private | theorem | PCQ | `DirectBundle5Arrow.abc_fixed_le_allDegrees_const` |
| private | theorem | PQ | `DirectBundle5Arrow.abc_fixed_le_allDegrees_const._proof_1_1` |
| private | theorem | PQ | `DirectBundle5Arrow.abc_fixed_le_allDegrees_const._proof_1_2` |
| private | theorem | PQ | `DirectBundle5Arrow.abc_fixed_le_allDegrees_const._proof_1_3` |
| private | theorem | PCQ | `DirectBundle5Arrow.abc_slope_one_const_le` |
| private | theorem | PCQ | `DirectBundle5Arrow.aux_tower_lt` |
| private | theorem | PCQ | `DirectBundle5Arrow.cg_atMost_mono` |
| private | theorem | PCQ | `DirectBundle5Arrow.cg_fiveExp_le_towerConst` |
| private | theorem | PQ | `DirectBundle5Arrow.cg_fiveExp_le_towerConst._proof_1_1` |
| private | theorem | PQ | `DirectBundle5Arrow.cg_fiveExp_le_towerConst._proof_1_2` |
| private | theorem | PQ | `DirectBundle5Arrow.cg_fiveExp_le_towerConst._proof_1_3` |
| private | theorem | PQ | `DirectBundle5Arrow.cg_fiveExp_le_towerConst._proof_1_4` |
| private | theorem | PQ | `DirectBundle5Arrow.cg_fiveExp_le_towerConst._proof_1_5` |
| private | theorem | P | `DirectBundle5Arrow.cg_tower_mono_right` |
| private | theorem | P | `DirectBundle5Arrow.cg_tower_shift` |
| private | theorem | PCQ | `DirectBundle5Arrow.constantZero_gt_tower6` |
| private | theorem | PQ | `DirectBundle5Arrow.constantZero_gt_tower6._proof_1_1` |
| private | theorem | PCQ | `DirectBundle5Arrow.constantZero_lt_termsConst` |
| private | theorem | PCQ | `DirectBundle5Arrow.discr_log_div_nonneg` |
| private | theorem | PCQ | `DirectBundle5Arrow.exp_tower2_le_tower3_succ` |
| private | theorem | PQ | `DirectBundle5Arrow.exp_tower2_le_tower3_succ._proof_1_1` |
| private | theorem | PCQ | `DirectBundle5Arrow.le_blockSize` |
| private | theorem | PQ | `DirectBundle5Arrow.le_blockSize._proof_1_1` |
| private | theorem | PCQ | `DirectBundle5Arrow.le_succ_mul_self_of_le` |
| private | theorem | PCQ | `DirectBundle5Arrow.log_two_le_one` |
| private | theorem | PCQ | `DirectBundle5Arrow.mem_sector_zero_pi_div_two_iff` |
| private | theorem | PCQ | `DirectBundle5Arrow.pow_mono_exp` |
| private | theorem | PCQ | `DirectBundle5Arrow.prime_ringOfIntegers_of_natPrime` |
| private | definition | PCQ | `DirectBundle5Arrow.ratSpectrumOfPrime` |
| private | theorem | PCQ | `DirectBundle5Arrow.ratSpectrumOfPrime._proof_1` |
| private | theorem | PCQ | `DirectBundle5Arrow.ratSpectrumOfPrime._proof_2` |
| private | theorem | PCQ | `DirectBundle5Arrow.ratSpectrumOfPrime.congr_simp` |
| private | theorem | PCQ | `DirectBundle5Arrow.ratSpectrumOfPrime_absNorm` |
| private | theorem | PCQ | `DirectBundle5Arrow.rat_absNorm_span_nat` |
| private | theorem | PCQ | `DirectBundle5Arrow.rat_div_num_den_of_coprime` |
| private | theorem | PCQ | `DirectBundle5Arrow.rat_integer_finrank` |
| private | theorem | PCQ | `DirectBundle5Arrow.rat_integral_cast` |
| private | theorem | PCQ | `DirectBundle5Arrow.rat_log_discr` |
| private | theorem | PCQ | `DirectBundle5Arrow.rat_logarithmicRadical_eq` |
| private | theorem | PCQ | `DirectBundle5Arrow.rat_logarithmicRadical_eq._simp_1_2` |
| private | theorem | PCQ | `DirectBundle5Arrow.rat_logarithmicRadical_eq._simp_1_3` |
| private | theorem | P | `DirectBundle5Arrow.rat_logarithmicRadical_eq._simp_1_4` |
| private | theorem | PCQ | `DirectBundle5Arrow.rat_spectrum_data` |
| private | theorem | PQ | `DirectBundle5Arrow.rat_spectrum_data._simp_1_1` |
| private | definition | P | `DirectBundle5Arrow.rat_spectrum_data.match_1_2` |
| private | definition | P | `DirectBundle5Arrow.rat_spectrum_data.match_1_4` |
| private | theorem | PCQ | `DirectBundle5Arrow.rat_valuation_int_eq_one_iff` |
| private | theorem | PCQ | `DirectBundle5Arrow.rat_valuation_reduced_div_ne_one_iff` |
| private | theorem | P | `DirectBundle5Arrow.self_le_two_pow` |
| private | theorem | P | `DirectBundle5Arrow.self_lt_two_pow` |
| private | theorem | PCQ | `DirectBundle5Arrow.serre_exp_le` |
| private | theorem | PQ | `DirectBundle5Arrow.serre_exp_le._proof_1_1` |
| private | theorem | PCQ | `DirectBundle5Arrow.serre_threshold_le` |
| private | theorem | PCQ | `DirectBundle5Arrow.spectrum_ext` |
| private | theorem | P | `DirectBundle5Arrow.step_le_kappa29` |
| private | theorem | P | `DirectBundle5Arrow.step_le_kappa30` |
| private | theorem | PCQ | `DirectBundle5Arrow.step_le_kappa37` |
| private | theorem | PCQ | `DirectBundle5Arrow.step_le_kappa39` |
| private | theorem | ∅ | `DirectBundle5Arrow.step_le_sumOfTwoBounds_kappa40` |
| private | theorem | ∅ | `DirectBundle5Arrow.step_lt_kappa31` |
| private | theorem | PCQ | `DirectBundle5Arrow.tower3_four_le_kappa22` |
| private | theorem | PQ | `DirectBundle5Arrow.tower3_four_le_kappa22._proof_1_1` |
| private | theorem | PQ | `DirectBundle5Arrow.tower3_four_le_kappa22._proof_1_2` |
| private | theorem | PQ | `DirectBundle5Arrow.tower3_four_le_kappa22._proof_1_3` |
| private | theorem | PQ | `DirectBundle5Arrow.tower3_four_le_kappa22._proof_1_4` |
| private | theorem | PQ | `DirectBundle5Arrow.tower3_four_le_kappa22._proof_1_5` |
| private | theorem | PQ | `DirectBundle5Arrow.tower3_four_le_kappa22._proof_1_6` |
| private | theorem | PQ | `DirectBundle5Arrow.tower3_four_le_kappa22._proof_1_7` |
| private | theorem | PCQ | `DirectBundle5Arrow.tower9_four_lt_termsConst` |
| private | theorem | PCQ | `DirectBundle5Arrow.tower9_four_lt_termsConst._proof_1_1` |
| private | theorem | P | `DirectBundle5Arrow.tower_add` |
| private | theorem | P | `DirectBundle5Arrow.tower_eq` |
| private | theorem | PQ | `DirectBundle5Arrow.tower_iterate_eq` |
| private | theorem | P | `DirectBundle5Arrow.tower_le_succ` |
| private | theorem | P | `DirectBundle5Arrow.tower_mono_right` |
| private | theorem | PCQ | `DirectBundle5Arrow.tower_strictMono_right` |
| private | theorem | P | `DirectBundle5Arrow.tower_succ_pos` |
| private | theorem | PCQ | `DirectBundle5Arrow.two_pow_le_comparisonConstantDiagonal` |
| private | theorem | PQ | `DirectBundle5Arrow.two_pow_le_comparisonConstantDiagonal._proof_1_1` |
| private | theorem | PQ | `DirectBundle5Arrow.two_pow_le_comparisonConstantDiagonal._proof_1_2` |
| private | theorem | PQ | `DirectBundle5Arrow.two_pow_le_comparisonConstantDiagonal._proof_1_3` |
| private | theorem | PQ | `DirectBundle5Arrow.two_pow_le_comparisonConstantDiagonal._proof_1_4` |
| private | theorem | P | `DirectBundle5Arrow.two_pow_two_pow_le_pow_four_pow` |
| private | theorem | PCQ | `tower3_lt_exp_tower2` |
| private | theorem | PCQ | `tower3_lt_exp_two_pow_two_pow` |

</details>
