# Cubic characters, one moving graph and two population estimates

These are mathematical readings on paper. The proofs below are edited expositions of the arguments read. No claim of formal verification or peer review is made.

| Argument | Scope of the second reading | Limit |
|---|---|---|
| [Cubic characters](fields/cubic_characters.md) | Theorem Q, Q1–Q12 including the universal lattice constant 2, both signatures, fixed absolute discriminant and the stated conditional support consequences. | No effective grid upper bound. The lattice equality example is for general unimodular lattices. The geometric quotient gives no count of all twists. |
| [Moving graph](skolem/moving_graph.md) | All twelve source charts for the fixed graph, ideal generation, determinant, boundary and mixed comparisons. The ratio is written explicitly. | This is a paper proof for one graph. No general resolution theorem follows. |
| [Selected pairs](fields/selected_pairs.md) | Both signs, the localized second moment and the simultaneous double-occupancy family. | The large-norm price is still open. |
| [Signed populations](fields/signed_populations.md) | Five forms, the moving configuration with cost 945B and a single-bit obstruction to clipping. | No counterexample to the signed target at the prescribed size. |

The cubic argument was checked by a separate reader against the complete mathematical draft. The last three arguments were checked independently from anonymous proof texts. The reading of each implication keeps all of its inputs. The support result uses the [quadratic argument](fields/quadratic_and_support.md). The two prices involve the same unrestricted rational-grid supremum with exactly fifteen slots. The [collective degree bound](fields/grid_price.md) still has an unknown residual degree.

The following refinement arose in the second reading. It is recorded separately from the two-reader results.

## Further coefficient calculation

For cyclic E the fixed mixed signs rule out every nontrivial cyclic permutation in Q7. Negating the permuted sign vector changes the number of negatives, and no positive scaling corrects a nontrivial rotation. Thus the totally real bound is N. At t=0, β′=β′³/(β′)² is already rational modulo squares. The scalar argument makes this at most one exceptional character per pure field. Hence the pair count in Q9 improves to Π+3N, and h₂(E)≤1+2N uniformly. The same replacement works in Q12, giving (1+46x bⱼ)D^(1/j) and the sufficient price 1+920b₄≤c(8,3). This does not assert that both branches of the complex case occur.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING conclusions

Two mathematical readings support the scopes listed in the table.

### CONDITIONAL inputs

The separate coefficient refinement awaits independent review.

### UNEXPLORED BRIDGE

Evaluate an upper price for the common grid.

### NEGATIVE REGISTER

Separate conditional clipping cannot replace the signed conclusion.

### DO-NOT-REDO

Keep free-exponent support estimates separate from fixed tower constants.

```yaml
completion_record:
  version: 2
  proved: "Two mathematical readings support the scopes listed in the table."
  open_assumptions: "The separate coefficient refinement awaits independent review."
  hunches: "Evaluate an upper price for the common grid."
  refuted: "Separate conditional clipping cannot replace the signed conclusion."
  do_not_redo: "Keep free-exponent support estimates separate from fixed tower constants."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Evaluate an upper price for the common grid."
  audit_needed: "Independent review for any extension of this scope."
  next_attack: "Evaluate an upper price for the common grid."
  deliverables_sha256: {}
```

</details>
