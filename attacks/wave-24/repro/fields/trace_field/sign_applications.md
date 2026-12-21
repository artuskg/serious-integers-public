# Real signs of scaled differents

## 1. LOAD-BEARING PROVED

The input in both applications is a nonzero element and a fractional ideal satisfying (β)𝔇 = I². A finite-unramified twist is nonzero and is square in the field or becomes square in a quadratic extension of trivial relative different. The [trace-form theorem](REPLAY.md) gives divisibility by four of the sum of the signs of β on the negative real places of a twist.

[At most three real embeddings](R09CubicSig88Apply.lean). Each nonempty negative mask has size two, with opposite signs of the base at its two places. Repeat the divisibility test after multiplying the base by any nonzero element generating a square ideal. That multiplier has equal signs on the pair. Taking another admissible twist as multiplier forces any two nonempty masks to agree. Thus one nonempty mask supplies a mixed base and mixed signs for every admissible twist, with the trivial adjustment. The result also specializes to degree at most three.

[Four marked real embeddings](R09Quartic88Apply.lean). Write p,q,A as real triples with Σp = Σq = 0 and Aᵢ² = pᵢqᵢ. The four signed sums V(A) use the patterns +++, +−−, −+− and −−+. Their sum is zero and their product is (p₀q₁−p₁q₀)². Suppose the field has degree four, e bijects the four indices with all its real embeddings and eⱼ(β) = cVⱼ(A) for a single c > 0. Injectivity excludes zero entries. The product is positive, so zero sum forces exactly two positive and two negative entries. The degree-four signature congruence now gives the same counts for every finite-unramified twist of β.

## 2. CONDITIONAL / PARTIAL / NUMERIC

If all masks are empty, the first application needs a square-principal multiplier giving mixed signs. With exactly three real places, realization of all square-principal sign patterns suffices. The quartic application presupposes a compatible indexing, common scale, triple data and ideal identity. Neither application counts fields.

### Source recovery and recorded checks

Use Lean 4.34.1 at 5045d0056413266e57c625dcd7c365b10e377c52 and Mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612. Verify the [enclosing checksums](../../SHA256SUMS) from their own directory. For each row below start with a separate empty source directory. Follow the joint order in [REPLAY](REPLAY.md). For R09Trace80.lean and R09Trace80Apply.lean copy exactly the bytes before the final checksum comment, retaining the last blank line and verifying the embedded digest. Use the other 18 inherited modules unchanged. Add only the four modules and checker for the chosen row.

| Stem | Consumer | Checker | Declarations | New |
| --- | --- | --- | ---: | ---: |
| R09CubicSig88 | simultaneous, atLive, atPatterns, rationalBoundary | [CheckAxioms_R09CubicSig88](CheckAxioms_R09CubicSig88.lean) | 929 | 89 |
| R09Quartic88 | identityOnTriples, countsOnFour, applied, twistSigns | [CheckAxioms_R09Quartic88](CheckAxioms_R09Quartic88.lean) | 898 | 58 |

Place the selected directory first on LEAN_PATH followed only by matching compiled libraries. For each of the five inherited stems and then the chosen stem compile Freeze, the bare stem, Apply and Audit in order. For each module M run `lean -j2 -DautoImplicit=false -DwarningAsError=true -o M.olean M.lean`. Run `leanchecker -v --fresh M` on Freeze, Apply and Audit of the chosen stem. Run the corresponding checker with Lean in a separate process. Require 24/24 modules, 4/4 new, the indicated declaration counts and zero legacy or unexpected axioms. Only propext, Classical.choice and Quot.sound are allowed. These are the archived run results. No post-packaging compilation is claimed.

## 3. HUNCHES & UNEXPLORED BRIDGES

An integral power basis suggests a test of the arithmetic input using the derivative of its minimal polynomial and the order of the real roots.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Over ℚ the unit input has empty masks and no mixed adjustment. On four coordinates disjoint negative pairs survive the finite congruence tests. The quartic determinant may vanish for real data alone. The embedding identities and nonzero β exclude that case.

## 5. DO-NOT-REDO & KILL CRITERIA

Reject an argument that checks just one base for pair uniqueness, chooses a different scale at each embedding or assumes the desired base signature. A balanced signature does not construct the arithmetic marking.

```yaml
completion_record:
  version: 2
  proved: "Pair rigidity and marked quartic balance under the displayed hypotheses."
  open_assumptions: "Empty-family supply and quartic realization remain open."
  hunches: "Try derivative signs for an integral power basis."
  refuted: "The rational input excludes unconditional mixed supply."
  do_not_redo: "Keep the twist quantifier after the common data."
  gate_c_delta: "0/6"
  gate_d_delta: "0/6"
  research_leverage: "Component reproducibility only."
  audit_needed: "Replay the specified environments independently before extending the contracts."
  next_attack: "Produce an actual scaled different with the required signs."
  deliverables_sha256:
    CheckAxioms_R09CubicSig88: "344293ef77fbb3e2c5e71abae07da498e58196d494c910f988252789ba9ae2e4"
    CheckAxioms_R09Quartic88: "b2f407cda27f23a41bfe75f778648cba99afa3c79d5e22db0200a0dd482750c4"
    R09CubicSig88: "e6c01cc2b2a7248070c00bcfe4c6d626857191485821eb9b1eb561b2a945ca0f"
    R09CubicSig88Apply: "726bce2ac531e887d855c57fc8ac22f138db86eea5720dcf60c0a1dcba56e60a"
    R09CubicSig88Audit: "946c3356a09581d687424fb42956b0798fa78e481c548bd1a81bd992f1d46904"
    R09CubicSig88Freeze: "88a602ff627a1b593115c4899c86320de9ff8f164aa9cf72c93c54eea0874c42"
    R09Quartic88: "64a4661871f3a7df9fa3e44b2894ce6c3e229026aaff94ea7035ffbb1a4f9b03"
    R09Quartic88Apply: "631316ab27384c7f30433b7dfcd9979f3f6d92478f3640fd09499156727d2cf5"
    R09Quartic88Audit: "42e42e1b9087d7ff1ce1f74c5fce85fd68a033d974604dbefa91e5a8dc30a24f"
    R09Quartic88Freeze: "eeb959d4cd46808b951ec934a6299fa1c00dd0397712d2ecb14f2ff9137973a9"
```
