# W12-P01 · Read the scheme-side definitions on four pointed curves

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Give a line-by-line mathematical reading of the scheme side of the sharp height statement.
For each definition give its inputs, output, quantifier order and a concrete evaluation or
a precise explanation of the additional data an evaluation needs. The four curves are fixed.

## Source map

Start at `SharpMordellConjecture.lean:237–284` for rings, forms, genus, points and good reduction.
Read `SharpMordellConjecture.lean:294–310` for the expansion and the universal extension in HeightWith.
Read `SharpMordellConjecture.lean:321–355` for the marked pair, degree, ideal and evaluation.
Follow pair conductors and height predicates through `SharpMordellConjecture.lean:369–393`.
The tensor powers, logarithmic tests, mass and canonical inequality are at
`SharpMordellConjecture.lean:407–449`. The chart and family data continue at
`SharpMordellConjecture.lean:462–514` and `SharpMordellConjecture.lean:529–583`.
Read the remaining scheme declarations through `SharpMordellConjecture.lean:592–746`.
Map them to the conjuncts at `SharpMordellConjecture.lean:748–785`. Account for every
scheme-side declaration, grouping only instances or repeated wrappers with identical roles.
Prior reading and its three conjectural identifications are given in
`attacks/wave-11/fable_w11_full_hindsight_rereview.md:96–116`.

## Four fixed inputs over ℚ

Take E₀ given by y²=x³−2x with origin O and parameter −x/y.
Take 11a1 given by y²+y=x³−x²−10x−20 with the same origin and parameter.
Take 277.a.277.1 given by y²+h(x)y+x²+x=0, h=(x+1)(x²+1), at P=(0,0) with parameter x.
Take the plane quartic X⁴+Y⁴=Z⁴ at [1:0:1] with parameter Y/Z.
Start with empty auxiliary divisor. Then mark (0,0) on E₀, (5,5) on 11a1,
(0,−1) on the genus-two curve and [0:1:1] on the quartic, respectively.
Check membership, separability, disjointness and bad primes of the pair as well as the curve.
Give a chart through the mark, a basis of regular differentials and their vanishing orders.
On the quartic identify the tangent section and the gap sequence from the canonical embedding.
For each example compute one actual leading coefficient and test a rescaled parameter.
Explain which sums absorb the rescaling by the product formula and which local terms change.

## Compare the predicates on these inputs

For IsLogarithmic write the equality ω=c(dlog u)^m with c in each W and u in the function field.
Show how a local unit, a generator at a node, and a valuation with a nonclosed centre enter.
For CanonicalLe track the single parameter and the independently chosen local sections.
Derive one finite-place witness and one certified archimedean bound at each of the four marks.
If an extremizer is approached by scalars, distinguish the supremum from an attained value.
For the 277 model compare the marked lattice and radii in
`attacks/wave-11/astra_w11_full_hindsight_rereview.md:9–25`.
State when a change of field preserves this calculation.
Compute a split pair from a genuinely nonsplit reduced divisor, recording degree versus cardinality.
Prove both conjuncts of SplittingProperties, including the tower over an already prescribed E.
For IsPsiHeight record the one family and presentation chosen before the universal curve.
The comparison constant is uniform over all matching pairs. One value at P cannot define it.
Build or obstruct PsiFibre on the constant three-punctured line with moving evaluation point.
Check relative ampleness, finite moduli over each field and the normalized presentation height.
Explain how n−1 in IsPsiHeight makes this genus-zero test a four-point moduli problem.
For each other genus supply an explicit representative, a bound, or the missing family datum.

## A disc-only calibration of all three height comparisons

Let a+b=c be primitive positive integers. On ℙ¹ mark ∞ and take Δ={0,a,c}.
With u=t the nonzero differences are ±a,±b,±c: prove diffHeight(0,a,c)=log c over ℚ.
Include every permitted u with a pole at ∞ and every splitting extension; identify the
affine change and the product-formula cancellation. Show that the bad primes divide abc
and test equality of this set. In genus zero only the polynomial branch of Pair.DiscLe contributes.
Use `SharpMordellConjecture.lean:638–658` for Pair.DiscLe, WeilOfDiscs, DiscsOfWeil,
DiscMordell and their size/stability premises. Locate DiscIsPsi separately at
`SharpMordellConjecture.lean:727–733`. Identify the normalized discHeight using the infimum.
Specialize DiscMordell to derive abc directly and display the dependence of s on ε.
Via t↦a(t−c)/(c(t−a)) the marks become {1,∞,0} and the evaluation point becomes a/c.
For a=1, b=N, c=N+1 compare log(N+1) with H₃/3=(log(N(N+1)))/3−(log A₃)/2,
A₃=πΓ(1/3)^3/Γ(2/3)^3. Their leading terms are log N and (2/3)log N.
Explain why a bounded-height error cannot identify this fixed-m height with the disc height.

## The cross-file implication

`BombieriLangHeights.lean:100–105` defines logJacobian and IsLogForm.
`BombieriLangHeights.lean:156–159` tests IsDivisorialForm, including its unit condition.
`BombieriLangHeights.lean:412–416` places LogFormsAreDivisorial in WithForms.
Try selecting a largest-valued product term and then one logarithmic determinant.
Treat a zero form, m=0, changes of projective chart and the existence of a nonzero determinant.
Supply the exact comparison with the curve predicate when the function field has dimension one.

## Exact chart starter

```python
from sympy import symbols, diff, expand
x, y = symbols("x y")
h = (x + 1)*(x**2 + 1)
F = y**2 + h*y + x**2 + x
assert [F.subs({x:0, y:b}) for b in (0, -1)] == [0, 0]
assert diff(F, y).subs({x:0, y:0}) == 1
assert 5**2 + 5 == 5**3 - 5**2 - 10*5 - 20
quartic = x**4 + y**4 - 1
assert diff(quartic, x).subs({x:1, y:0}) == 4
assert expand(quartic.subs(x, 1)) == y**4
```

Return the annotated declaration map, the four benchmark columns and the cross-file proof.
Record vacuous specializations explicitly and give an inhabited positive control for each.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
