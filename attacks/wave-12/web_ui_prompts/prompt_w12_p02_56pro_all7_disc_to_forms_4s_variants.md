# W12-P02 · Which of the seven 4s losses actually follows from discs?

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Prove, narrow or refute a local-to-global implication for each of the seven occurrences.
Use the line of the receiving predicate as the row key. Words such as marked, relative,
uniform, diagonal and field describe different axes of the same table.

## The seven receivers in the archive

Let A₁₆=ack 16 (s+5), A₁₉=ack 19 (s+5), Nⱼ=nestedBound j s, ε=1/(s+1).
Each receiver adds 4s to its displayed base constant. The seven rows are:
1. `SharpMordellConjecture.lean:593` DivisorFormsAt 0 n s, 2≤n≤s, base N₂₄.
2. `SharpMordellConjecture.lean:594` DivisorFormsAt g n s, g>0, g+n≤s, base N₂₃.
3. `SharpMordellConjecture.lean:670` HeightWith g s, g>0, g≤s, base A₁₉.
4. `SharpMordellConjecture.lean:671` PoleHeightAt g n s, g>0, g+n≤s, base A₁₉.
5. `SharpMordellConjecture.lean:674` CanonicalHeightWith g n s with the same bounds, base A₁₉.
6. `SharpMordellConjecture.lean:677` DivisorFormsAt 0 n s, 2≤n≤s, base A₁₆.
7. `SharpMordellConjecture.lean:678` DivisorFormsAt g n s, g>0, g+n≤s, base A₁₉.

Supply the actual premise for every row, including any auxiliary or stronger inequality.
At lines 669–671 the positive-genus disc and pair premises are explicit neighbours.
LineHeightWith at `SharpMordellConjecture.lean:667–669` is the genus-zero comparison.
For the nested rows check `SharpMordellConjecture.lean:195–203` and
`SharpMordellConjecture.lean:638–654`; justify any change of constant or extra hypothesis.
In particular test the stability boundary n=2 in genus zero, and g+n versus field degree.
A similarly shaped conjunct elsewhere in the statement is only a proposed implication.

## Reconstruct the unmarked estimate

The paper argument appears in `attacks/wave-11/fable_w11_full_hindsight_rereview.md:191–205`.
`SharpMordellConjecture.lean:47–60` gives a witness field K and local expansions for HeightLe.
`SharpMordellConjecture.lean:88–108` defines the forms, independent local families and extension.
`SharpMordellConjecture.lean:306–310` asks for every E/F and every positive m.
Prove that the two monic witnesses at 2g and 2g+1 generate the function field:
use their single pole and control the degree over the generated subfield, including base change.
Construct an analytic map of the disc and prove extension across its centre.
Bound the error in the ratio of the monic witnesses on radius 1/8.
On radius 1/16 prove injectivity before charging the mass of a single sheet.
Derive |η₀|·|μ|^m ≤ (256/π)^(m/2) at each infinite place.
At finite places distinguish a bounded fraction from a function regular on the open disc.
Use the Gauss valuation and the limit of multiplicative radius-r norms as r increases to 1.
Check the pole countercontrol 1/(πᵥ−X) with a nonarchimedean uniformizer πᵥ.
Prove change of variable for logarithmic derivatives; state which subfield contains each witness.
Pass to KE, transport integrality and mass upward and divide out [KE:E] in the conclusion.
Track [F:ℚ]≤s and the multiplicities at infinity to get the additive cost per relative degree.

## Marked, divisor and genus-zero cases

`SharpMordellConjecture.lean:144–158` bounds values of the very same finite linear combination.
`SharpMordellConjecture.lean:178–193` puts divisor evaluations in the splitting field.
Use these bounds to prove that the subdisc misses each allowed pole, or exhibit an obstruction.
At a marked point unit L^{2/m} mass allows pole order at most m−1; identify where regularity
is still needed at finite places, where the archive uses a different predicate.
For PoleHeightAt construct the requested χ′ with SamePoints before varying m.
For CanonicalHeightWith handle both card(Δ)=n and degree(Δ)=n and arbitrary pointed base change.
For DivisorFormsAt use every split, even if the first disc witness was supplied over another field.
Compare `SharpMordellConjecture.lean:385–393`, `SharpMordellConjecture.lean:436–449`
and `SharpMordellConjecture.lean:542–555` with `SharpMordellConjecture.lean:578–594`.
In genus zero the pole window consists of 0 alone. The substantive source is diffHeight.
Handle all n, including 2 and arbitrarily many punctures; three punctures alone settle one slice.
Test colliding marks and a nonsplit effective divisor. Exhibit the precise product formula used.
Give the best proved loss for each variant, including a vacuous case if its antecedent fails.
Distinguish a universal comparison with fixed slack from the unexplained historical choice of 4.

## Exact control for the univalence constants

```python
from fractions import Fraction as Q
from math import factorial
outer, inner = Q(1,8), Q(1,16)
ratio_error = 2*outer/(1-2*outer)
derivative_error = outer*ratio_error/(outer-inner)
assert ratio_error == Q(1,3) and derivative_error == Q(2,3)
assert sum(Q(8**k, factorial(k)) for k in range(4)) > Q(256,3)
```

With π>3 the last comparison proves ½ log(256/π)<4; its decimal is about 2.2002.
Return seven verdict rows with a field diagram, paid constant and exact dependency for each.
A single failed extension step should identify the affected rows and leave other proofs intact.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
