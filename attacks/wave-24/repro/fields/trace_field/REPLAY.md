# The scaled trace form over a number field

## 1. LOAD-BEARING PROVED

Let F be any number field in Type 0. Let σ be nonzero. Suppose σ is square in F or becomes square in a quadratic extension of relative different one. Then its norm to ℚ is square. For every nonzero β and fractional ideal I with (β)𝔡_F = I², the signature changes by a multiple of eight on replacing β by βσ. The sum of the signs of β over embeddings where σ is negative is divisible by four.

The two closed proofs are R09Field85.viaPairing and R09Field85.viaBlij. They share the same mathematical inputs. Each has type R09Trace80.FieldGoal. The norm clause precedes the quantifiers on β and I. R09Field85.degreeFour supplies the twist bound when the degree is at most four. A balanced β then gives a balanced twist.

R09Chart83 provides a simultaneous ideal chart and the trace bit from the determinant modulo eight. R09Pairing83 identifies the characteristic square correction with the trace of multiplication for every integral multiplier. R09Blij83 supplies the congruence between signature and characteristic square, for unimodular integer forms and then self-dual trace lattices. The assembly uses neither an assumed ArithmeticFactors decomposition nor a class field theorem.

## 2. CONDITIONAL / PARTIAL / NUMERIC

Application requires the actual finite-unramified hypothesis. The signature conclusions also require the scaled different to be an ideal square. In arbitrary degree the guarded zero result retains base balance and an absolute twisted signature bound of four. This bundle does not construct a marked family, a balanced different witness, or a class-group estimate.

### Reproduction

Use Lean 4.34.1 commit 5045d0056413266e57c625dcd7c365b10e377c52 and Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612. Use the matching compiled Mathlib and dependency directories, with no other project objects. Verify the enclosing reproduction checksums. Copy the sources into an empty directory. Put that directory first on the Lean search path. Use relative filenames.

For each stem below compile the suffixes Freeze, the empty suffix, Apply and Audit in that order. For a module M use `lean -j2 -DautoImplicit=false -DwarningAsError=true -o M.olean M.lean` and `leanchecker -v --fresh M` for the specified leaves. Run each CheckAxioms file as an ordinary source with Lean in a separate process. The checking files enumerate the indicated modules and test their axiom dependencies.

| Environment | Ordered stems | Fresh leaves of last stem | Checker | Expected declaration count |
| --- | --- | --- | --- | ---: |
| Chart | R09Trace80, R09Chart83 | Freeze, Apply | CheckAxioms_R09T83_Chart.lean | 484 |
| Pairing | R09Trace80, R09Pairing83 | Freeze, Apply | CheckAxioms_R09T83_Pairing.lean | 528 |
| Congruence | R09Trace80, R09Blij83 | Freeze, Apply | CheckAxioms_R09T83_Blij.lean | 604 |
| Joint | R09Trace80, R09Chart83, R09Pairing83, R09Blij83, R09Field85 | Freeze, Apply, Audit | CheckAxioms_R09Field85.lean | 840 |

Use a fresh output directory per environment. Require the expected module and declaration counts and zero unexpected axioms. The only permitted axioms are propext, Classical.choice and Quot.sound. For R09Trace80.lean and R09Trace80Apply.lean the source ends with a blank line. A final checksum comment marks this boundary in the packaged files. Copy all preceding bytes including that blank line and verify the digest in the comment before replay. For the remaining 22 Lean files use every byte. The source spans reproduce the exact inputs. This copy has not been independently rebuilt after packaging.

## 3. HUNCHES & UNEXPLORED BRIDGES

A concrete balanced scaled different would let the degree-four application decide the twisted signature without an extra bound. That construction is a separate problem.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Base balance cannot be dropped. Over ℚ with β = σ = 1 and I the unit ideal the twisted signature is one. A congruence modulo four alone cannot distinguish zero from four. Eight positive signs also give a nonzero multiple of eight outside the small-degree range.

## 5. DO-NOT-REDO AND KILL CRITERIA

Do not use a new characteristic witness for each multiplier. Check the order of quantifiers and the joint consumers. Reject a weakened modulus or any new premise in either closed route. Counts overlap across environments and cannot be added.

~~~yaml
completion_record:
  version: 2
  proved: "Square norm and signature congruence, with a balanced low-degree corollary."
  open_assumptions: "Concrete applications need finite unramifiedness and, for signatures, a scaled different witness."
  hunches: "Constructing the witness may yield an unconditional family application."
  refuted: "The rational unit example refutes the omission of base balance."
  do_not_redo: "Do not replace the modulus eight by four."
  gate_c_delta: "0/6"
  gate_d_delta: "0/6"
  research_leverage: "A joint field theorem with two checked assembly routes."
  audit_needed: "Replay the exact source set on any new toolchain or after edits."
  next_attack: "Supply a balanced scaled different in a concrete family."
~~~
