# Reproducing eleven component proofs in three independent rows

## 1. LOAD-BEARING PROVED

Each link names the application of a frozen contract. The limits in the last column travel with the result.

| Application | What the proof supplies | What is still required |
| --- | --- | --- |
| [Incidence81](r09/R09Incidence81Apply.lean) | One full three-dimensional chart, a primitive normal family and charges for distinct central planes with constants 15228, 539 and 410000 | Realization and effective arithmetic prices |
| [Descent84](r09/R09Descent84Apply.lean) | A stabilizer bit test and inertia detection recover the two global comparison fields and the original consumer | Transitivity, detection and the arithmetic input for a common action |
| [Span84](r09/R09Span84Apply.lean) | A primitive annihilator of size at most max(1,2H²) in a box of radius H, uniform across charts of a deficient set | The full branch of this interface takes Incidence or SharpFull |
| [Wild88](r09/R09Wild88Apply.lean) | With w(s)=β, the diagnostic w(η)=β+w(s) vanishes. Local formulas and finite mixed cancellation follow with their specified inputs | The unramified arithmetic comparison, local tests, companion rows and global column sums |
| [Grid80](r27/R27Grid80Apply.lean) | PARTIAL. TVOne is equivalent to absence of complete bad rows and to DenseTests | Both slopes in the dense case. The single diagonal upgrade also needs comparison |
| [Locus81](r27/R27Locus81Apply.lean) | Either TestGrid gives the same Grid and TVOne. In dimension at most one separate proper exceptions suffice | Properness of the accumulated locus in higher dimension |
| [Metrics84](r27/R27Metrics84Apply.lean) | Reduced is equivalent to Geometry together with Grid. Uniform comparison costs c + ∣ε∣d on the same exceptional set | Geometry and the arithmetic bounds at one reference. TVOne alone suffices for the original implication |
| [Boundary80](r31/R31Boundary80Apply.lean) | PARTIAL. The boundary test reduces exactly to two nonproportional contacts | A regular principal open through each eligible point with the original preparation |
| [Edge80](r31/R31Edge80Apply.lean) | PARTIAL. The signed circuit obstruction and the higher-nullity alternative reduce the child residual to Left | Pending for both Derivative and Restriction |
| [Layers81](r31/R31Layers81Apply.lean) | The two-row scalar equivalence and the translated polynomial criterion, with a guarded application to widths | The actual presentation, isolation and request guards |
| [Three84](r31/R31Three84Apply.lean) | The separated three-row scalar equivalence with both end tests, and exact residual equivalences | Unpresented no-cusp requests and prepared nonseed cusps |

The last two scalar theorems are proved with their displayed binders. The endpoint implications still take the remaining inputs. None of these eleven applications settles an archive statement.

## 2. CONDITIONAL / PARTIAL / NUMERIC

Use Lean 4.34.1 at 5045d0056413266e57c625dcd7c365b10e377c52 and compatible Mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612. Verify the enclosing SHA256SUMS from its own directory. Use [checks.tsv](checks.tsv) for the ten acceptance batches, including the two applications sharing R31T80. [order.tsv](order.tsv) also records eight earlier batches for source recovery only. The counts are per environment and overlap.

[prepare.py](prepare.py) uses the standard library of Python 3.9 or later. From this directory run `python3 -B prepare.py R31T80` to verify that batch. Adding `--out "$FRESH"` materializes its original sources in a new, external directory with an existing parent. Give each batch its own empty search root. [sources.json](sources.json) records the stored digest, removed line suffixes indexed from zero and original terminal LF count. The key is the recovered digest. Verify it before building. Both Frozen modules keep their original names in distinct environments.

The two protected statements come by reference from this checkout. Every Row 27 batch additionally needs an authorized copy of the external statement interface specified by `--interface "$FILE"`. Its exact SHA-256 is `3ceeb58dc38e6800f5b726fb16a971051d50b0b2b64a5f67a2b867fb32e1004b`. The program places this file at OAI/NumberTheory/Vojta/Statements.lean in the new root. This is a vocabulary dependency. The external proof is neither provided nor admitted. Missing or different bytes stop reconstruction. To check all sources without writing any, use `python3 -B prepare.py ALL --interface "$FILE"`.

For one batch, work in its recovered directory with LEAN_PATH containing only that directory followed by the pinned compiled libraries. In ordinal order replace module dots with slashes to obtain the file stem. Compile each non-check entry using `lean -j2 -DautoImplicit=false -DwarningAsError=true -o "$stem.olean" "$stem.lean"`. Omit both -D flags for default entries. For Descent84 the four new strict flags are evidenced by the original construction commands. The replay log records source hashes and omits compiler flags. Strict mode is recommended for its inherited four modules.

After compilation run `leanchecker -v --fresh "$module"` on every fresh=1 entry using its dotted name. Finally run `lean "$stem.lean"` for each check entry, comparing the resolved counts, new declarations where reported and unexpected axioms with checks.tsv. The allowed axioms are propext, Classical.choice and Quot.sound. The only inherited exception is sorryAx on PolynomialValues.statement in Row 27 or SkolemPositivity.statement in Row 31. It must never reach a new declaration. Row 09 has no exception. The inherited R31T64Driver is a command module. Check its source, compilation and commands separately from the ownership count.

## 3. HUNCHES & UNEXPLORED BRIDGES

The full and deficient estimates suggest a common bound with one choice of planes. A comparison of local frames may reduce the number of metric tests needed at one fixed exceptional set. Neither application is assumed here.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Putting w(s)=0 into the old formula leaves β. A divergent diagonal need not witness a complete bad row. Individual simplicity can miss a common root, and smoothness alone can miss an aligned end face.

## 5. DO-NOT-REDO AND KILL CRITERIA

Reject changes to the normal family between estimates, a scalar depending on the group element, an exceptional set chosen after the heights, or a new observation replacing the actual return. Stop on a changed source hash, unresolved owner, failed leaf or additional axiom.

~~~yaml
completion_record:
  version: 2
  proved: "Eleven component contracts across ten environments, including three partial reductions."
  open_assumptions: "Arithmetic realization, common proper exceptions and residual geometric inputs."
  hunches: "Price the same chart and the same exceptional set uniformly."
  refuted: "The old zero correction fails when the half-valuation bit is one."
  do_not_redo: "Keep distinct environments and all original guards."
  gate_c_delta: "0/6"
  gate_d_delta: "0/6"
  research_leverage: "Preserves the exact interfaces needed for a uniform estimate."
  audit_needed: "Recheck the recovered sources, compilation order and axioms in a clean environment."
  next_attack: "Test the remaining conditions on one common witness."
~~~
