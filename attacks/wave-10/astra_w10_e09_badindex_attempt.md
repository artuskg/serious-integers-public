# E09-Joint closes at 32 generating components

The two archived abc statements imply the full sharp Szpiro statement. `W1011.badIndex` proves the local index inequality for every globally minimal integral Weierstrass curve of nonzero discriminant and every bad prime, including 2 and 3. Rational abc alone now gives all three rational conjuncts. The final theorem is exported in both the requested curried form and the two-premise conjunction form. [Local and rational theorems](../lean_direct/DirectArrow_E09Joint_Complete.lean#L1245-L1265) · [Joint exports](../lean_direct/DirectArrow_E09Joint_Complete.lean#L1269-L1277)

## Closed cases

| Literal chart | Bound on the archive’s `localIndex` | Proof |
|---|---:|---|
| I₀ | 1 at good reduction | [Small discriminant order](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L94-L108) |
| Iₙ, n ≥ 1 | ≤ n, split and nonsplit. A rootless tangent cone at the origin also gives ≤ 2. | [Multiplicative bounds](../lean_direct/DirectArrow_E09Joint_Complete.lean#L1071-L1141) |
| II, III, IV | 1, ≤ 2, ≤ 3 | [II](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L280-L313) · [III and IV](../lean_direct/DirectArrow_E09Joint_Complete.lean#L548-L585) |
| I₀*, Iₙ* for n ≥ 1 | ≤ 4 in both cases | [Residual cubic](../lean_direct/DirectArrow_E09Joint_Complete.lean#L604-L690) · [Positive starred family](../lean_direct/DirectArrow_E09Joint_Complete.lean#L730-L768) |
| IV*, III*, II* | ≤ 3, ≤ 2, 1 | [IV*](../lean_direct/DirectArrow_E09Joint_Complete.lean#L475-L546) · [III* and II*](../lean_direct/DirectArrow_E09Joint_Complete.lean#L414-L456) |

A unit change preserves the literal subgroup index by an additive equivalence on affine points. Tracking the scale through the Tate construction gives a chart with scale exactly one on a globally minimal input. A putative scaling step would give an integer model contradicting global minimality. [Additive equivalence and index](../lean_direct/DirectArrow_E09Joint_Complete.lean#L128-L186) · [Unit-scale chart](../lean_direct/DirectArrow_E09Joint_Complete.lean#L771-L863)

For Iₙ, integral translations centre the two partial derivatives to precision $p^{n+1}$. A singular difference chord between sections of the same depth $k$ forces opposite, distinct tangent directions. This gives two labels when $2k<n$. At $2k=n$, the constant coefficient identity would force $p^{n+1}$ to divide the final coefficient $a_6$, contradicting the discriminant order. That depth needs one label. For positive Iₙ*, the simple root of the residual cubic gives one outer coset. The difference of two inner sections is smooth or belongs to that outer coset, which leaves at most two inner cosets. [Nodal centring](../lean_direct/DirectArrow_E09Joint_Complete.lean#L871-L946) · [Depth and directions](../lean_direct/DirectArrow_E09Joint_Complete.lean#L996-L1124) · [Starred coset cover](../lean_direct/DirectArrow_E09Joint_Complete.lean#L693-L768)

## Verification and custody

The input pin was `408d4d95c7391ab02052bcd0db65d4b8474fbd0f`. All 41 archive members matched both their pinned Git blobs and the extracted files. The three local prerequisite modules were built from byte-identical pinned sources. The shared branch advanced during the attempt. Its changes did not touch these inputs or the verification tools. [Archive local index and target](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L221-L252) · [Original local goal](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L110-L115)

**Lean 4.34.1** at `5045d0056413266e57c625dcd7c365b10e377c52`, with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Compilation, `leanchecker -v` replay and the stored-declaration audit exited 0. With the requested 240-second timeout, the toolkit reported **0 warnings, 0 errors, 212 stored declarations and 174 theorems**. The source contains zero `sorry` or `admit` tokens. Exact type checks passed for the expanded bad-index goal, full rational clause, curried joint theorem and conjunction form. The audit found zero nonstandard axioms and zero transitive archive-placeholder dependencies. All three imported placeholder controls fired. The 19 explicit axiom prints each returned only `propext`, `Classical.choice` and `Quot.sound`. Compile, replay and audit took 47.153, 4.711 and 8.444 seconds. [Axiom prints](../lean_direct/DirectArrow_E09Joint_Complete.lean#L1279-L1297) · *Toolkit audit* *(private archive)*

Two checked witnesses over the 5-adics exercise the chord construction and the exact-order hypothesis in II*. Exact rational arithmetic embedded at $p=2,3,5,7$ separately checked 7,951 ordered pairs on nodal examples and 7,830 ordered pairs of singular sections on starred examples. The kernel proofs quantify over all primes and sections. [Concrete witnesses](../lean_direct/DirectArrow_E09Joint_Complete.lean#L1150-L1214)

The pinned graph has 41 statements and 40 unary SCCs. Closing the nine unary arrows and E08-Joint required 33 generating SCCs. Adding the proved E09-Joint gives **32**, whose closure reaches all 41 statements. Each of these 32 SCCs has no incoming rule from outside it. Removing any one of the 32 generators lost coverage in the recomputation. The new wiki submission records the change for curation. [Pinned edge inventory](../checks/webui_audit_w4_08_carbon_check.py#L376-L426) · [New hyperedge](../lean_direct/DirectArrow_E09Joint_Complete.lean#L1269-L1277)

| SHA-256 | Object |
|---|---|
| `e127a3da74ddf3f796a0b86e76bbfa8bf88e5e9df5a4410a58ad31c770bfb2d1` | New Lean source, 64,495 bytes |
| `5a7176499d75cd27b3a3977eda14c66e79de656da5314a0c033a7ed0019feb54` | Kernel-replayed object |
| `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` | Original statement archive |
| `aae29e6f5184fa170577482c0222f082cd64e5afcca7e9e16897941b27a59567` | W10 field proof |
| `047ed7bcffe602b416ff1955e677a26a98b2fc086e6292ccae2b0355275197d7` | W10 rational conjuncts 1 and 2 |
| `86e0761049125c8eac9d19f4a324d7a38ec9524cee3b9ee132934ad948571f5e` | W10 prior local-index proof |

The certificate used `python3 tools/lean_4341_toolkit.py compile attacks/lean_direct/DirectArrow_E09Joint_Complete.lean --timeout 240` with the three freshly built prerequisite objects in its output library and four `--expect-theorem` checks. A fresh checkout can build and replay the dependencies in order with

```sh
python3 tools/lean_4341_toolkit.py verify-all attacks/lean_direct \
  --include-untracked --files DirectArrow_E09Joint_Complete.lean --timeout 240
```
