# Polynomial values on the integer lattice

**Source only.** The [original statement](../../../../statements_only/statements_only/PolynomialValues.lean) must resolve as module `PolynomialValues`. [Pencil](Pencil.lean) imports an additional Vojta statement interface that is absent from this distribution. [The inventory](../modules.json) gives its exact module and hash. The local source is readable but a clean public build of this group is unavailable.

The [reduction](R27.lean) originally required a fixed-curve resolution premise. [Split55](Split55.lean) discharges that premise. Its prior fresh check reported 481 declarations, 134 in the module and no disallowed axioms. The independent specification review accepted the unconditional resolution and the remaining conditional theorem. The final statement still needs TVSpec, Geometry and RemainingCounts. An unconditional resolution lemma does not discharge those three premises.

Fresh kernel checks covered 461 declarations for the cusp collection (114 local) and 443 for the cover collection (96 local). Both reported zero disallowed axioms. The receipt and review arrays in the inventory list cusp first, then cover. Independent specification review was qualified because several imported definitions and the full axiom policy were absent from the review materials. [R27Cusp56](R27Cusp56.lean) treats the distinct levels of $(x^2-y^3)^2+y$, with bound $20\cdot2^{56}N^{7/8}$ for $N\ge8^{64}$. [R27Cover56](R27Cover56.lean) repairs the exceptional equation in the cover argument under its typed prerequisites. A surface, the required integral reduction and normalized height estimates remain to be constructed.

<details>
<summary>Scope and verification record</summary>

### LOAD-BEARING conclusions

The independent check accepts the resolution of the fixed-curve premise and the conditional implication.

### UNRESOLVED questions

The height grant, the geometric model and the remaining counts are still required. The two later sources still need an independent comparison with all imported definitions and the named axiom list.

### HUNCHES

None.

### NEGATIVE REGISTER

The isolated double cusp cannot settle the count for every polynomial.

### DO-NOT-REDO

Retain the fixed exceptional equation in the cover. Separate distinct levels from the number of preimages.

```yaml
completion_record:
  proved: "The independent check accepts the resolution of the fixed-curve premise and the conditional implication."
  open_assumptions: "The height grant, the geometric model and the remaining counts are still required. The two later sources still need an independent comparison with all imported definitions and the named axiom list."
  hunches: "none"
  refuted: "No new refutations"
  do_not_redo: "Retain the fixed exceptional equation in the cover. Separate distinct levels from the number of preimages."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Source verification for values/findings.md"
  audit_needed: "The height grant, the geometric model and the remaining counts are still required. The two later sources still need an independent comparison with all imported definitions and the named axiom list."
  next_attack: "Construct the surface and height comparison needed for the exceptional set."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/values/Split55.lean 191152d0a9f3038a8ac2f26e0c4e05c8dd213c1b6163ded8fccac0e47d332a30"
```

</details>
