# Reproducing the Wave 24 results

There are two Lean source collections with complete local imports and two source-only collections. The cubic 2-torsion paper has its own arithmetic checks. Keep the Lean collections in separate directories. In particular, the three modules named `Frozen` have different meanings. The arithmetic checks require Python 3.10 or later, the standard library and enabled assertions.

| Result | Evidence and limits |
|---|---|
| [A reached pencil](surface_frontier.md) | One plane meeting, two logarithmic charts and the remaining exceptional fibre. The joint application and the height input are open. |
| [Dihedral reciprocity](fields/cubic_dihedral_reciprocity.md) | The ordinary rank of a marked quartic from a cubic arithmetic pairing. [Exact certificates](fields/check_cubic_dihedral.py) exhibit 43 fields and two different sign ranks for the same ordinary group. |
| [Sharp trigonal bounds](fields/cubic_sharp_trigonal.md) | For a nontrivial ordinary mark, h ≤ min(4 h_K, 2 h_K⁺) and h_K⁺ = h⁺/2 in either signature. Includes the narrow character quotient, the alternating sign pairing, and [independent exact certificates](fields/check_cubic_trigonal_sharp.py) for both sharp constants. |
| [Marked quartic comparison](fields/cubic_trigonal.md) | Given a full common roster and a nonidentity character, the cubic two-torsion count is at most 16 times the quartic count in real signature and 8 times it in mixed signature. Includes two dyadic counterexamples. |
| [Twisted cubic models](fields/cubic_twists.md) | For either signature, $D^{0.26015+o(1)}$ for ordinary 2-torsion assuming G1–G5. A separate argument removes G5. The [exact checks](fields/check_cubic_twists.py) cover the numerical comparisons and three chord examples. |
| [Totally real cubic fields](fields/cubic_window.md) | A paper bound of $D^{0.26088+o(1)}$ for ordinary 2-torsion with the listed standard inputs. No effective threshold. |
| [One transverse blowup](skolem/one_blowup.md) | A common polynomial block and both charts, assuming the initial embedded model. |
| [Terminal charts](skolem/terminal_charts.md) | A common list, a resolved four-variable family and the remaining frame and history hypotheses. |
| [Crossed wires](wires/rate.md) | [RateJets](wires/RateJets.lean) proves the characteristic-zero single-block supremum. Non-attainment is a separate paper deduction. [QuadraticRate](wires/QuadraticRate.lean) proves the earlier lower bound by descent. The [two rectangular certificates](wires/finite.md) check interpolation determinants. |
| [Embedded fields](fields/findings.md) | [The master reduction](fields/Row09MasterReduction.lean) is an equivalence. [The unconditional cubic result](fields/Unconditional44C.lean) supplies two degree-three slices. [Grid lower bounds](fields/grid_sizes.md) passed independent paper review in symbolic form. The value 788,290 comes from a separate exact computation. |
| [Ordinary cubic 2-torsion](cubic_two/manuscript.md) | The pointwise exponent $137/500=0.274$ passed [three-family paper review](cubic_two/verification.md). Formal verification and human peer review remain open. The comparison uses checked arXiv v1 formulas. The journal PDF returned HTTP 403 and remains unchecked. The astronomically large constant gives no effective crossover. No priority claim. |
| [Polynomial values](values/findings.md) | The fixed-curve resolution has prior independent kernel and specification checks. The [moving-curve estimate](values/findings.md#uniform-moving-curves) passed independent paper review under the stated incidence hypotheses. The geometric construction, selection and external interface remain separate. |
| [Recurrences](skolem/findings.md) | Prepared transitions and initial lists. The uniform solver construction remains open. The local comparator and external definitions are unavailable in this distribution. |

## Additional paper proofs

[Marked quartics and signed pairs](fields/marked_levels.md) proves the signed converse and separates a conditional counting inequality from the missing level distribution.

[Ordered image charts](skolem/ordered_charts.md) gives a common presentation under strict resolution and an example where the projection leaves a base ideal unresolved.

[Controlled pivots](skolem/controlled_pivots.md) treats a singular chart, its local repair and a conditional width bound in dimension three.

[Surface balance](surface_balance.md) derives the residue and Euler identities, describes the zero-intersection pencil and tracks a signed real frame.

[Pairs of cubic square ideals](fields/cubic_pairs.md) reduces the average proximity question to a planar count and gives a conditional normal test. The determinant bound for three directions requires odd discriminant or odd squarefree contents. The line count uses an additively cyclic quotient. [From a sector pencil to a last shear](values/sector_ruling.md) states the geometric and arithmetic inputs separately.

[Cubic square ideals](fields/cubic_ideals.md) gives the conductor dictionary, small-term and arc bounds, and an explicit counterexample to transferring a lattice count. [Collective equations and short windows](fields/slots_and_windows.md) separates a degree obstruction from a sufficient upper bound that remains open. A series argument compares the phase charges independently of the finite totals. See [the review scope](calibration_review.md).

[Cubic characters and companion proofs](character_review.md) gives the scope of the
paper checks on [ordinary cubic two-torsion](fields/cubic_characters.md),
[the moving graph](skolem/moving_graph.md), [quadratic inverse pairs](fields/selected_pairs.md)
and [signed rational populations](fields/signed_populations.md). The two torsion
applications share a grid constant whose price remains open.

[Linear growth on a resolved plane](values/surface_growth.md) gives the generic rings and the additional hypotheses for Laurent coordinates.

[Distinct polynomial values on the integer plane](values/Count.md) proves a conditional power saving via one simultaneous Jacobian comparison. [Compulsory grid factors and weighted quadratic covers](fields/grid_price.md) separates a degree obstruction from an upper bound on actual classes. The [independent review](comparison_review.md) records the hypotheses and the boundary between paper verification and finite arithmetic.

[Quadratic torsion, support and collisions](fields/quadratic_and_support.md) gives the conditional estimates and exact collision identities. [Independent findings and finite controls](fields/quadratic_review.md) give the three-family scope of V, Y and B1, and the two-family scope of 1+240b₃ and the elementary abelian quotient law. The sufficient quadratic price 364(1+b₄) uses the same unrestricted grid as the cubic price 2+1380b₄. Neither upper price has been paid. The [review table](calibration_review.md) records the scope of W, D and F.

[Shared radicals on rational populations](fields/populations.md) proves the obstruction to separate pair pricing. The small-population construction is a candidate awaiting independent review. It leaves the fixed-population question open.

[Local polynomial estimates and the sheared quartic](values/local_and_sheared.md) gives the two local implications and the degree and radius tests. The complete polynomial-value assertion remains open.

## Offline verification

From this directory in a checkout containing the original statements, use a shell with pipeline failure propagation. Each command and output comparison must succeed. The cubic example and slot verifiers reject optimized Python because it disables their assertions.

~~~bash
set -o pipefail
python3 -IBS replay.py --dry-run
python3 -B -O fields/check_cubic_dihedral.py | diff -u fields/check_cubic_dihedral.expected.txt -
python3 -B -O fields/check_cubic_trigonal_sharp.py | diff -u fields/check_cubic_trigonal_sharp.expected.txt -
python3 -IBS fields/check_cubic_trigonal.py | diff -u fields/check_cubic_trigonal.expected.txt -
python3 -IBS fields/check_cubic_examples.py | diff -u fields/check_cubic_examples.expected.txt -
python3 -IBS fields/count_slots.py | diff -u fields/count_slots.expected.txt -
python3 -IBS fields/check_grid_price.py | diff -u fields/grid_price.expected.txt -
python3 -IBS fields/check_populations.py | diff -u fields/populations.expected.txt -
python3 -IBS wires/check_minors.py | diff -u wires/check_minors.expected.txt -
python3 -B cubic_two/check.py
python3 -B cubic_two/check_edges.py
~~~

The [cubic check instructions](cubic_two/environment.txt) give the command order and exit codes. Compare with the [arithmetic transcript](cubic_two/expected.txt) and [boundary transcript](cubic_two/edges.expected.txt). Run the two negative controls separately. Each must report `nonpositive exponent margin` and exit **1**.

~~~sh
python3 -B cubic_two/check.py double
python3 -B cubic_two/check.py shave
~~~

The [line-by-line review](cubic_two/review.md) separates the universal proof from the finite checks. The [local checksums](cubic_two/SHA256SUMS) cover the other files in the cubic directory.

The [module inventory](modules.json) pins source bytes in build order, the original challenge files, the absent external dependencies, the advertised declarations and hashes of earlier execution records. The [checksums](SHA256SUMS) cover every other file in this directory. The dry run checks all sources against the inventory and prints the exact Lean inspection code without invoking Lean. It lists missing dependencies for the two source-only collections. The external receipt and review hashes identify historical runs and assessments and are unnecessary to run these checks.

Two source-only files, `R27Cover56.lean` and `R31Expand56.lean`, omit one empty line at the very end. The inventory retains each original SHA-256 in `terminal_lf_restore`. The dry run reconstructs the original bytes in memory by appending one LF and verifies both digests. All other Lean sources are byte-identical to the originals.

## Kernel replay instructions

Use [Lean 4.34.1](https://github.com/leanprover/lean4/commit/5045d0056413266e57c625dcd7c365b10e377c52) and a clean, prepared [Mathlib checkout](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612) at the specified revisions. Use its pinned Lake dependencies and standard compiled cache. Set `MATHLIB` to that checkout and `BUILD` to a fresh writable directory. These commands retain their output directories, including failed attempts.

~~~sh
python3 -IBS replay.py --run wires --mathlib "$MATHLIB" --out "$BUILD/wires"
python3 -IBS replay.py --run fields --mathlib "$MATHLIB" --out "$BUILD/fields"
~~~

The runner compiles in dependency order, checks module resolution, prints theorem types, checks ownership and transitive axioms of the named declarations, and calls `leanchecker -v --fresh`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed for those results. The unmodified field statement includes an admitted lowercase theorem and serves as a negative control. The general propositions use the uppercase definitions. The runner checks selected endpoints. A mathematical review must also check that the definitions express the intended problem.

The prior runs used these source hashes. The reproduction driver in this package has received an offline inventory test only. Its first complete independent kernel run is pending. No new whole-statement closure is asserted.

## Further proofs and review scope

See the [review table](calibration_review.md), [prime towers](fields/prime_towers.md), [two-scale estimates](fields/two_scales.md), [cubic projection](fields/cubic_projection.md), [scalar estimates](fields/scalar_excess.md) and [coefficient calculation](fields/cubic_coefficients.md).

<details>
<summary>Scope and verification record</summary>

### LOAD-BEARING conclusions

The inventory checks local import order, source bytes and selected theorem names. The rectangular determinant checks have deterministic reference output.

### UNRESOLVED questions

Running the new kernel driver end to end requires the specified Lean and Mathlib revisions. Two other collections lack interfaces.

### HUNCHES

None.

### NEGATIVE REGISTER

Using one shared module directory would conflate different definitions of Frozen.

### DO-NOT-REDO

Reject a run with an unexpected module path or a theorem that depends on the archive placeholder.

```yaml
completion_record:
  proved: "The inventory checks local import order, source bytes and selected theorem names. The rectangular determinant checks have deterministic reference output."
  open_assumptions: "Running the new kernel driver end to end requires the specified Lean and Mathlib revisions. Two other collections lack interfaces."
  hunches: "none"
  refuted: "No new refutations"
  do_not_redo: "Reject a run with an unexpected module path or a theorem that depends on the archive placeholder."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Source verification for README.md"
  audit_needed: "Running the new kernel driver end to end requires the specified Lean and Mathlib revisions. Two other collections lack interfaces."
  next_attack: "Reproduce each self-contained collection in its own fresh directory."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/modules.json 88d2f16293149b21dae0b21e8faf18784e62082cb7c0ced0d0e3820a2dd02b5e"
```

</details>
