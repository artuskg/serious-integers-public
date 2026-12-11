# W15-P01 · A Laurent expansion at infinity on an actual elliptic curve

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Construct concrete data over ℚ for the smooth projective completion of E₀ given by Y²Z = X³ − 2XZ², the rational point O = [0:1:0], and a homomorphism j from its scheme function field to ℚ((t)). Use Lean 4.34.1 with Mathlib v4.34.1. The exact name is SharpMordellConjecture.Arithmetic.SmoothCurve.IsExpansion. It is a proposition with two clauses. The ambient structure, its algebra of constants, its genus and its point are in SharpMordellConjecture.lean:241-275.

Verbatim from `SharpMordellConjecture.lean:294-295`

```lean
def IsExpansion {F : Type} [Field F] {C : SmoothCurve F} (x : C.Point) (j : C.field →ₐ[F] F⸨X⸩) : Prop :=
  (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ localRing x.centre
```

The 88 audited support modules already give Pair 3 at the level of implications and a nonempty genus-two scheme domain. They supply ring examples but no curve-level expansion. Pair 4 already passes with marked hypotheses. The new deliverable is an inhabitant with a named curve, point and algebra map, followed by its actual use. Distinguish a supplied curve with a proved local hypothesis from the universally quantified height premise.

1. Construct the projective smooth proper geometrically integral cubic and its section, giving the constants action on its literal function field. In the chart Y ≠ 0 use t = −X/Y and w = −Z/Y. Derive w = t³ − 2t w² with ∂/∂w a unit at the origin. Construct the infinite power series by recursion or the complete local ring, then its map on fractions. Give the actual map from the generic stalk and prove compatibility with the base field.
2. Identify the local ring with the image of the stalk in the function field. Prove maximal ideal (t) in the local DVR, injectivity, residue field ℚ, and the all-f condition by writing every nonzero f as t^k times a unit. Treat zero using Mathlib's actual convention for Laurent order. Check j(t) has order one, j(x) has order −2, and a rational function with cancellation such as (y²−x³)/x maps to −2. Truncations certify individual coefficients only. Explain why the substitution t ↦ t² fails the first clause although it preserves the sign of nonzero orders.
3. Instantiate the positive-genus row at g=1 and good reduction outside 2. For the marked row try the point (0,0) with the evaluation ideal in the affine complement and verify the good marked model, the value predicate, distinctness and extension conditions. Print a hypothesis-by-hypothesis application for both rows, including any disc bound still needed. Use SharpMordellConjecture.lean:126-127, SharpMordellConjecture.lean:276-282, SharpMordellConjecture.lean:306-310, SharpMordellConjecture.lean:326-355 and SharpMordellConjecture.lean:369-389. Another concrete model, 11a1 or 277.a, is acceptable if its actual section and completed local ring are easier to exhibit. The audited threshold for the different control y²=x³+1 at p=3 is ⌈m/4⌉ for the invariant m-form. Use it as an independent check on later integral-form calculations.

## Python 3.12 + SymPy starter

```python
import sympy as s
t = s.symbols("t")
bound = 23
def truncate(f):
    return s.series(f, t, 0, bound).removeO().expand()
w = t**3
for _ in range(6):
    w = truncate(t**3 - 2*t*w**2)
assert truncate(w + 2*t*w**2 - t**3) == 0
assert w == t**3-2*t**7+8*t**11-40*t**15+224*t**19
x, y = t/w, -1/w
assert s.cancel(-x/y) == t
print("w jet", w, "principal terms", x.as_leading_term(t), y.as_leading_term(t))
```

Return a complete importable witness and a minimal consumer when possible. State what was actually compiled and replayed, and list the transitive axioms used. If compilation is unavailable, give the mathematical proof, the checked algebraic identities and the smallest unfilled Lean declaration separately. An archive endpoint proved with sorry cannot serve as the witness.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
