# A smaller sufficient cubic coefficient

Use [the cubic character argument](cubic_characters.md), including its definitions of N, Π, the twist, the grid and the finer cover in Q12. This is a separate refinement.

## Further coefficient calculation

For cyclic E the fixed mixed signs rule out every nontrivial cyclic permutation in Q7. Negating the permuted sign vector changes the number of negatives, and no positive scaling corrects a nontrivial rotation. Thus the totally real bound is N. At t=0, β′=β′³/(β′)² is already rational modulo squares. The scalar argument makes this at most one exceptional character per pure field. Hence the pair count in Q9 improves to Π+3N, and h₂(E)≤1+2N uniformly. The same replacement works in Q12, giving (1+46x bⱼ)D^(1/j) and the sufficient price 1+920b₄≤c(8,3). This does not assert that both branches of the complex case occur.

Indeed a mixed vector of three signs has one or two negatives. Negation exchanges those counts, and a nonidentity rotation moves the exceptional entry. The pure branch has a single rational square class after the common twist. For the selected cover the coefficient is bounded using 2+12(1.4452+6/e)<46. At g=3, x=20 gives 46x=920.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING conclusions

The common twist fixes the cyclic sign pattern and the pure branch costs at most one character.

### CONDITIONAL inputs

Use Q7 and Q12 and the same unrestricted rational grid.

### UNEXPLORED BRIDGE

Bound the grid size at the displayed price.

### NEGATIVE REGISTER

The calculation alone gives no numerical upper bound for the grid.

### DO-NOT-REDO

Count exceptional characters only once per field.

```yaml
completion_record:
  version: 2
  proved: "The common twist fixes the cyclic sign pattern and the pure branch costs at most one character."
  open_assumptions: "Use Q7 and Q12 and the same unrestricted rational grid."
  hunches: "Bound the grid size at the displayed price."
  refuted: "The calculation alone gives no numerical upper bound for the grid."
  do_not_redo: "Count exceptional characters only once per field."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Bound the grid size at the displayed price."
  audit_needed: "Review any stronger conclusions separately."
  next_attack: "Bound the grid size at the displayed price."
  deliverables_sha256: {}
```

</details>
