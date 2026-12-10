# W12-P06 · Certify a smaller archimedean ceiling for genus-one discs

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Seek two distinct certificates: a universal improvement on |μ|⁴|c₄|≤495 and an E₀-specific
upper bound below 4.05 for |μ|⁴. Prove each with the full complex coefficient constraints.
A feasible infinite disc supplies the opposite direction; treat it as a lower certificate.

## Known bounds and their scope

`SharpMordellConjecture.lean:44–50` defines the algebra, leading coefficient, and one monic
witness at each of k=2,3,4. The condition is coefficientwise at every integer exponent.
`attacks/wave-11/fable_w11_core_hybrid_shtukas_and_t1.md:185–215` supplies the normalization,
exact low-order identities, a certified complex disc with μ⁴=6751/2500, and the ceiling.
`attacks/wave-11/fable_w11_core_hybrid_shtukas_and_t1.md:217–234` separates an order-four
feasible point from numerical local optima and states the still-open 4.05 target.
Fix E₀: y²=x³−2x, c₄=96. Its current upper certificate gives 165/32=495/96.
The fourth-order relaxation admits (73+14√3)/24>4.05. A fifth or later constraint,
or a genuinely infinite-order analytic invariant, is essential to the requested threshold.
The asymmetric lower certificate already exceeds the inversion-symmetric bound 8/3.

## Reconstruct the inequalities before optimizing

Use the invariant elliptic logarithm z with dz=dx/(2y+a₁x+a₃). Relate it explicitly to −x/y.
Rotate the source parameter to take μ⁴>0 for E₀; retain complex jet parameters.
For z=μs/u(s) normalize u(0)=1. For E₀ expand the Laurent uniformization using e₁=2/5,
e₂=4/75 in z²℘(z)=1+Σeⱼz^{4j}. Check the convention for y and the sign of z.
Write each independent monic function as its triangular pole-order basis plus a constant.
Identify exactly which coefficient can be removed by that constant after clearing the pole.
Keep independent complex lower-order corrections in the pole-3 and pole-4 witnesses.
A rescaling over ℂ supplies a relaxed upper test even when the archive witness field is algebraic.
For a lower bound show that its coefficients and μ are allowed in the stated field/embedding.

Eliminate the three witnesses successively using their shared substitution u(s).
Track bounds for real and imaginary parts as squared rational polynomial inequalities.
Derive constraints at least through orders five and six; state the effect of every free jet.
Either give an exact elimination, a rational sum-of-squares certificate, or a compact
box subdivision with outward-rounded interval bounds and an independently replayable covering.
Prove compactness of every domain you subdivide, including free constants after normalization.
Test conjugation, rotation and inversion symmetries before restricting the parameter space.
For an upper proof an infeasible finite relaxation suffices. For a lower witness prove all tails.
Re-run the fourth-order feasible point in the same encoding as a positive feasibility control.
A rounded local maximum or empty optimizer output is a search result.

## Change the complex structure

Use the controls j=1728 (E₀), j=0 (y²=x³−1), j=−32768 and the non-CM 11a1.
Use 11a1: y²+y=x³−x²−10x−20, c₄=496, Δ=−11⁵.
A rational model for j≠0,1728 is y²=x³−3k x−2k with k=j/(j−1728).
Verify its j-invariant before using the j=−32768 specialization.
Report each radius in a specified invariant-differential coordinate; compare dimensionless
products |μ|⁴|c₄| and |μ|⁶|c₆|, giving a discriminant control wherever useful.
At j=0 the c₄ product is identically zero; derive a nonvacuous upper bound in weight six.
Compute a certified lower radius in each case or specify the precise tail estimate missing.
For a universal certificate treat variable c₆ and the limit to the cusp.
Improvement at four chosen j-values can coexist with a larger universal extremum.
Normalize changes of Weierstrass scale and test twists using those weights.

## Exact lower and upper controls

```python
from fractions import Fraction as Q
from sympy import Rational, sqrt
lo, old, target = Q(6751,2500), Q(165,32), Q(81,20)
assert Q(8,3) < lo < target < old and 96*old == 495
assert (73+14*sqrt(3))/24 > Rational(81,20)
j = -32768
k = Q(j,j-1728)
A,B = -3*k, -2*k
assert 1728*4*A**3/(4*A**3+27*B**2) == j
```

For the E₀ upper certificate give a rational endpoint strictly below 81/20 or the best
certified replacement with a proved reason a named relaxation stops there.
For the universal ceiling give the value, its invariant normalization, and where compactness
or cusp control enters the proof. For every lower bound give a coefficient-and-tail certificate.
Return a four-curve table of proved intervals and a second table for finite jet feasibility.
The exact extremum, attainment, and the validity of a uniform constant receive separate verdicts.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
