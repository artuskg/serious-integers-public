# Embedded fields and ramification support

The archive file [ClassGroupsAndFields](../../../../statements_only/statements_only/ClassGroupsAndFields.lean) fixes the definitions. Use module name `statements_only.ClassGroupsAndFields`. The count concerns subfields inside a fixed algebraic closure. It includes a finiteness assertion and the exact five-exponential constant.

- [SupportToMalle](SupportToMalle.lean) transports support bounds to the index bound using a genuine [discriminant witness](DiscriminantWitness.lean). For each prime dividing the discriminant, an absolute automorphism has index positive and at most the discriminant valuation. The cubic tail and the support implication have different hypotheses.
- [R09CGT](R09CGT.lean) exports `support_to_CGT`. The target torsion constant uses degree parameter $(d+1)\ell$. Low-degree support alone cannot be substituted in this formula for all torsion orders.
- [Row09MasterReduction](Row09MasterReduction.lean) proves both `master` and `radicalMaster`. For every degree at least three, every natural $g$ and every positive squarefree support $m$, the original embedded-field bound with the stated constant is equivalent, as a universally quantified law, to the entire ten-part statement. Replacing a positive $m$ by its radical preserves the support set and only reduces the right side. The unconditional low degrees are supplied in the same module. The high-degree premise remains open.
- [Unconditional44C](Unconditional44C.lean) applies the normalized reduction to actual cubic estimates. Its conclusion is the nearly-linear count and the positive-index Malle upper estimate at degree three. It does not prove the high-degree support premise.

The prior combined kernel check reported 292 declarations, 94 in the master module and no disallowed axioms. The independent specification check accepted the equivalences with their original guards. The witness and embedding results also appear in the later combined check. The statement's placeholder is unnecessary for those conclusions.

<details>
<summary>Scope and verification record</summary>

### LOAD-BEARING conclusions

SquarefreeHigh is equivalent to the original ten clauses. The degree-three counting and index estimates have unconditional proofs.

### UNRESOLVED questions

The squarefree support bound for every degree at least three remains open.

### HUNCHES

None.

### NEGATIVE REGISTER

The lowercase statement includes an admitted proof. It cannot serve as evidence for an unconditional conclusion.

### DO-NOT-REDO

Reject any consumer whose axiom list contains the placeholder. Keep the exact constant and the embedded-field convention.

```yaml
completion_record:
  proved: "SquarefreeHigh is equivalent to the original ten clauses. The degree-three counting and index estimates have unconditional proofs."
  open_assumptions: "The squarefree support bound for every degree at least three remains open."
  hunches: "none"
  refuted: "No new refutations"
  do_not_redo: "Reject any consumer whose axiom list contains the placeholder. Keep the exact constant and the embedded-field convention."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Source verification for fields/findings.md"
  audit_needed: "The squarefree support bound for every degree at least three remains open."
  next_attack: "A proof of squarefree high-degree support would supply the missing premise."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/fields/Row09MasterReduction.lean 5ad85c30691960dd96ff4c79283b4e94aa66c40aec172040c489bd6696fcd930"
```

</details>
