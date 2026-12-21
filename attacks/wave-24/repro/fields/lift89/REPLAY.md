# Binary characters and kernels of lifts

**Scope.** Finite abelian groups and finite binary test spaces.
**Limit.** The theorem does not construct a class group or an unramified extension.

## 1. LOAD-BEARING PROVED

Let X = Hom(G,C₂). A lift of b ∈ X is a homomorphism to C₄ reducing to b. [GroupLaw](R09Lift89Freeze.lean) and [its application](R09Lift89Apply.lean) give the following assertions.

1. Existence is equivalent to b vanishing on G[2]. The number of liftable characters, including zero, is the order of 2G ∩ G[2].
2. If a lift exists, adding twice a character acts freely and transitively on lifts. Two lifts have equal kernels exactly when the translating character is 0 or b. For b ≠ 0 all lifts are onto, so twice the number of distinct kernels is the order of X. Lifts of zero are never onto.
3. For linear π from S to G[2] put L_b(s) = b(πs). A lift forces L_b to vanish on all S. Surjectivity of π gives the converse. For any linear marking i from X to S the function Q(b) = L_b(i b) is additive on the radical of its polarization. The value 1 obstructs a lift.

## 2. CONDITIONAL / PARTIAL / NUMERIC

Use Lean 4.34.1 at 5045d0056413266e57c625dcd7c365b10e377c52 and Mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612. Start with a fresh private directory. Put the listed source files in it, without inherited project objects. Set LEAN_PATH to that directory followed only by the matching compiled library roots.

Use the single stem R09Lift89 and its [axiom checker](CheckAxioms_R09Lift89.lean).

For each stem in order compile the four files ending in Freeze, the bare stem, Apply and Audit, in that order. For each module M use `lean -j2 -DautoImplicit=false -DwarningAsError=true -o M.olean M.lean`. Run `leanchecker -v --fresh M` separately for R09Lift89Freeze, R09Lift89Apply and R09Lift89Audit. Then run `lean -j2 -DautoImplicit=false -DwarningAsError=true CheckAxioms_R09Lift89.lean` in a separate process. Verify the import list, source hashes and physical owners as well as the resolved declarations in the checker.

The recorded replay has 4/4 modules, 4/4 new, 153 checked declarations and 153 new. All three fresh leaves returned zero. Require zero legacy and unexpected axioms and only propext, Classical.choice and Quot.sound. These counts describe this one environment. Packaging involved no recompilation.

## 3. HUNCHES & UNEXPLORED BRIDGES

An arithmetic application would have to identify the test map, prove surjectivity and identify the objects counted by distinct kernels.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

These are boundary checks for the existing full-test criterion. The controls on C₂ and C₄ both have zero diagonal and zero polarization for their chosen markings. The bit on C₂ fails the full test at (0,1). Reduction on C₄ lifts by the identity. In additive notation 0 corresponds to multiplicative +1. Even on the radical it does not decide lifting. A zero test map also shows why the reverse implication needs a guard.

## 5. DO-NOT-REDO & KILL CRITERIA

Reject a count that halves the zero-character fibre. Test the first and second characters of C₄ × C₂ separately. They give two and zero kernels respectively.

```yaml
completion_record:
  version: 2
  proved: "Entire two-torsion criterion, translation action and kernel counts."
  open_assumptions: "The reverse test needs an onto map. Arithmetic realization is separate."
  hunches: "Test a proposed arithmetic correspondence on both small groups."
  refuted: "No new refutations"
  do_not_redo: "Retain the zero-character branch."
  gate_c_delta: "0/6"
  gate_d_delta: "0/6"
  research_leverage: "Component reproducibility only."
  audit_needed: "Replay the specified environments independently before extending the contracts."
  next_attack: "Identify a concrete onto test space."
  deliverables_sha256:
    CheckAxioms_R09Lift89: "8712995fee010755b12d40053cd21cf1e6f167e09ae821a8369338245deaca67"
    R09Lift89: "16cfdcc89f4ec78a0c6373f73d93beb7197fdca7c2c855bcebe233957ec513ae"
    R09Lift89Apply: "d92e1697f3312c64965ec44fff9c0738419b905696c540306e15ab785b22a267"
    R09Lift89Audit: "293ccfb96ac6784c39b107abdcca758c53575226934ff9cdd01a2029c9442a49"
    R09Lift89Freeze: "9b105883ca75d60154bb52f609f24c9fcee4d335eee6c1a3935fae4ccfaf2611"
```
