# Marked representatives and the exact missing mass

**Scope.** Let G be finite abelian, X = Hom(G,C₂), d = dim X and h = 2^d. Fix a linear map j from X to G[2].
**Limit.** Arithmetic labels, representatives and coverage must be supplied separately.

## 1. LOAD-BEARING PROVED

For each nonzero w ∈ X put U_w = {x ∈ X ∣ w(jx) + x(jw) = 0}. Take finite, possibly empty label families. [Valid](R09Fibres89Freeze.lean) requires a representative for each label, every representative in U_w, and equality of labels exactly when the representatives differ by a multiple of w. The [application](R09Fibres89Apply.lean) gives a unique compatible embedding into U_w/⟨w⟩ independent of all representative choices.

Write N for the total number of labels, M for the total number of quotient classes missed, R for the evaluation form of j and s for the rank of R + Rᵗ. The exact count is

    4(N + M) = h ((h − 1) + (2^(d − s) − 1)).

The two summands count all nonzero marks and those in the radical. Equality for 4N holds exactly with complete coverage modulo each line. The coarser bound 2N ≤ h(h − 1) is sharp exactly with completeness and symmetry of R. A surjection on each U_w with exactly those coset fibres produces a complete valid graph.

Put Z = 2G ∩ G[2], r₄ = log₂(card Z) and e = dim(G[2]/(im j + Z)). Then rank R + e + r₄ = d and s ≤ 2 rank R. If u = 2(e + r₄) − d is positive there is a nonzero radical mark. Under completeness, replacing d − s by u gives a lower bound on 4N. Adding a map into Z to j preserves the evaluation form, upstairs kernels and price ceiling.

## 2. CONDITIONAL / PARTIAL / NUMERIC

Use Lean 4.34.1 at 5045d0056413266e57c625dcd7c365b10e377c52 and Mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612. Start with a fresh private directory. Put the listed source files in it, without inherited project objects. Set LEAN_PATH to that directory followed only by the matching compiled library roots.

Copy the four library modules from each of [evaluation86](../evaluation86/) and [radical86](../radical86/), in that order, followed by the four local modules. Use stems R09Evaluation86, R09Radical86 and R09Fibres89. Use the [local checker](CheckAxioms_R09Fibres89.lean).

For each stem in order compile the four files ending in Freeze, the bare stem, Apply and Audit, in that order. For each module M use `lean -j2 -DautoImplicit=false -DwarningAsError=true -o M.olean M.lean`. Run `leanchecker -v --fresh M` separately for R09Fibres89Freeze, R09Fibres89Apply and R09Fibres89Audit. Then run `lean -j2 -DautoImplicit=false -DwarningAsError=true CheckAxioms_R09Fibres89.lean` in a separate process. Verify the import list, source hashes and physical owners as well as the resolved declarations in the checker.

The recorded replay has 12/12 modules, 4/4 new, 532 checked declarations and 178 new. All three fresh leaves returned zero. Require zero legacy and unexpected axioms and only propext, Classical.choice and Quot.sound. These counts describe this one environment. Packaging involved no recompilation.

## 3. HUNCHES & UNEXPLORED BRIDGES

The arithmetic problem splits into validity and coverage. If only validity is available, count missing cosets before taking a total.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

These are controls on the hypotheses. On the binary plane a complete nonsymmetric example has N = 3, M = 0 and strict coarse inequality. Removing one label leaves a valid family with N = 2 and M = 1. The symmetric identity example has N = 6. With d = 0 there are no marks and both totals vanish.

## 5. DO-NOT-REDO & KILL CRITERIA

Reject equality without coverage, or a representative test that permits two different labels for the same coset. Compare the two rank-one controls before inferring symmetry.

```yaml
completion_record:
  version: 2
  proved: "Choice-independent embeddings, missing-mass formula, two equality criteria and a rank bound."
  open_assumptions: "Representatives must satisfy all three Valid fields."
  hunches: "Check the arithmetic coset criterion independently of completeness."
  refuted: "No new refutations"
  do_not_redo: "Keep label and missing-class counts distinct."
  gate_c_delta: "0/6"
  gate_d_delta: "0/6"
  research_leverage: "Component reproducibility only."
  audit_needed: "Replay the specified environments independently before extending the contracts."
  next_attack: "Construct arithmetic representatives with an exact equality test."
  deliverables_sha256:
    CheckAxioms_R09Fibres89: "3253ad3aaa41e5425deb4e71c9d99937be626400db6035f5d5b96031dcf32060"
    R09Fibres89: "1a629924d0858d6f3e1e6147c340e4b044c8fab7b49eca87f66b5bd643045307"
    R09Fibres89Apply: "b135f856d9cd2bd19923b9b4e3824979cb6b4cb05bff4320a6b311fd2f785379"
    R09Fibres89Audit: "b88877842407f0f7d83491a3152f9d137469547a2d9d3373aca71c326a93ef79"
    R09Fibres89Freeze: "79a742ca14276925940ca7ede1a2173ba1ee82f3aa26abb2601a5a2a237b5bd6"
```
