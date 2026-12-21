# Recovering the earlier application proofs

## 1. LOAD-BEARING PROVED

The [historical table](historical_checks.tsv) records eight earlier replay environments indexed by [order.tsv](order.tsv). They supply 28 application references across three rows. There are 13 in Row 09, seven in Row 27 and eight in Row 31. The environment R09T80 also contains the already referenced trace application. Its declaration count remains in the table. The [other ten environments](checks.tsv) have separate counts.

Each row names its checks in log order. Where a batch has several checkers, the declarations column follows that order. Counts overlap across environments. The compiled and strict columns count module occurrences, excluding checker files. The fresh column counts successful independent leaf invocations. The last two columns identify the input inventory and the recorded replay output.

## 2. CONDITIONAL / PARTIAL / NUMERIC

Verify the enclosing checksums and use the [recovery procedure](README.md) with its exact Lean and library revisions. Each row of the historical table needs its own clean directory. Select the batch with `python3 -B prepare.py BATCH --out "$FRESH"`. For either Row 27 batch also pass `--interface "$FILE"`. Its required digest is 3ceeb58dc38e6800f5b726fb16a971051d50b0b2b64a5f67a2b867fb32e1004b. The interface is an external prerequisite. This package supplies no external proof.

Follow the ordinal, mode and fresh flags in [order.tsv](order.tsv). Run each checker as a source in a separate process after its imports. Compare against the historical table. The sole inherited exception in the indicated environments belongs to PolynomialValues.statement or SkolemPositivity.statement respectively. No new declaration has this exception.

The stored application spans identify repository bytes. Of the 28, only [R09Lattice74Apply](r09/R09Lattice74Apply.lean) needs restoration of an extra terminal LF. Its stored digest is 49417f7d68f8a311b68d0e4496f4b69585ddc8bca06bbca80cbbe9f2963e05e1. The recovered digest is 7083482a4cab0d6861a9a7750fccd15011109270ecb72c546ed1dc2881893885. Use [sources.json](sources.json) for all dependencies as well.

## 3. HUNCHES & UNEXPLORED BRIDGES

A future independent rebuild could compare the declaration inventories of the restored environments. These tables record prior runs only.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Using the stored Lattice application verbatim fails the original digest test. Combining same-named Frozen modules from different environments also loses source identity.

## 5. DO-NOT-REDO & KILL CRITERIA

Stop if any digest, imported interface, leaf result or axiom list differs. An isolated application file does not supply its dependency closure.

```yaml
completion_record:
  version: 2
  proved: "Checked application spans, import closures and recorded batch totals."
  open_assumptions: "An external statement interface is required for Row 27."
  hunches: "Compare restored declaration inventories in separate environments."
  refuted: "The stored Lattice application differs by one terminal LF."
  do_not_redo: "Keep the environments separate and stop on a digest mismatch."
  gate_c_delta: "0/6"
  gate_d_delta: "0/6"
  research_leverage: "Component reproducibility only."
  audit_needed: "Replay the specified environments independently before extending the contracts."
  next_attack: "Recover each batch before a new replay."
  deliverables_sha256:
    table: "c317c594993ef96144699f025bd409bd56362a61958d7ea6aea11af5a3a4a144"
    recovery: "7b84662a7eb6f14e97d8999fe223ad0570fb27bb7ee7df6dd33fa68e2939df9e"
    order: "ff0f7a16407d400418f4aac78289da519ca77fa3260f326ac0f33e38d2bc0b2f"
    sources: "f4cc35182c8dc0560f273f5d7c37d0d5da6e263f3a34d5431a8ed5f5fccfd920"
```
