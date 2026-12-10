# W12-P11 · Trace the factorial exponent, pole window and 22-fold jump

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Find an actual derivation of the constants, or prove exactly how far their provenance is
identifiable from the statements. Track the factorial exponent, the pole-order window and
the outer iteration independently before proposing a common Frobenius-free mechanism.

## Literal comparison of printed budgets

`AbcInequalityRelative.lean:14–28` defines absolute height, radical and RelativeAt.
Here r=[F:k]. The coefficient 1+1/(n+1) multiplies the radical plus the normalized
log discriminant of F; the separate error term depends on the base field k.
`AbcInequalityRelative.lean:35–36` inserts C=2^{2^H}, E=2^H, H=((r+3)!)^160(n+2)².
`AbcInequalityFields.lean:57–58` has the triple exponential with innermost exponent
((d+3)!)^{80(d+1)}(n+2)^{d+1}; its fixed-degree formula at `AbcInequalityFields.lean:68`
has a double exponential. Distinguish relative from absolute degree even when k=ℚ.
Let Q_d=((d+3)!)^80(n+2); the two cores are Q_d^{d+1} and Q_d².
Explain exactly which comparisons survive specializing d=1 and why the outer towers differ.
The open provenance of 160 and the window calculation are recorded in
`attacks/wave-11/fable_w11_core_hybrid_shtukas_and_t1.md:157–163` and
`attacks/wave-11/fable_w11_core_hybrid_shtukas_and_t1.md:271–276`.

## Test an explicit mechanism

Try symmetrizing r conjugates with the three points 0,1,∞. Construct the actual action,
stabilizer and field extension. The three distinguished points may already be fixed.
Price the discriminant of the extension, local ramification and transfer of normalized height.
Test a determinant or exterior-power degree that gives 80 before the precision square.
If using a log-orbifold cover, produce its boundary weights and show how the optimized
surface inequality changes the height of an individual section. Check any extra different.
If using a Milnor–Wood/Vojta argument, name the exact induction and loss at each stage.
Compare the candidate losses with `EffectiveSubspace.lean:50–51` and its usage at
`EffectiveSubspace.lean:61–68`. Verify the dependence on rank, degree and precision.
A matching upper bound needs a chain of inequalities in the right direction at every edge.
A claim that 160 is necessary needs a lower example, an optimality theorem or unique
reconstruction under stated assumptions. Larger exponents also give weaker valid bounds.

## Derive the window on its own terms

`SharpMordellConjecture.lean:44–50` asks for all bounded monic orders k from 2g through 4g.
Use the gap theorem for the pointed curve to construct functions at every k≥2g.
For the abstract semigroup {0}∪[2g,∞) find its minimal generators and first product at 4g.
The actual pole semigroup may contain smaller orders. Exhibit one example where it does.
At finite places prove multiplicative coefficient bounds for bounded Laurent series.
At infinity test a binomial-square example and explain the independent constraint at 4g.
Compare genus 1 and a genus-two marked Weierstrass point. Separate existence of functions
by Riemann–Roch from boundedness with a common substitution, and from generation of a ring.
Vary the upper endpoint by one and test whether the same archimedean constant can follow.
A formal genus-zero window has k=0 alone; state which geometric argument disappears.

## Unwind the jump without materializing a tower

`SharpMordellConjecture.lean:12` defines J(G)(b)=G iterated `G^[99](b)` times at b.
`SharpMordellConjecture.lean:72–75` iterates J on b↦ack(4b+21,b+5).
At g=s=1 the point-height precision is 1/2, slope 3/2 and the additive term is nestedBound 22 1.
Its innermost seed at b=1 is ack(25,6). The 22 is an iteration on *functions*.
Trace the adjacent depth 23 at `SharpMordellConjecture.lean:200–203` and depth 24 at
`SharpMordellConjecture.lean:727–733` and `SharpMordellConjecture.lean:759–764`.
Distinguish a constant obtained by a comparison/packaging argument from a lower bound.
Construct a symbolic recurrence with separate variables for precision, arity and marked points.
Predict one level or shift not used in fitting it, and check against a different printed endpoint.
If several induced bounds fit, exhibit two explicit mechanisms or monotone inflations and
say exactly what extra proof input would distinguish them.

## Exact small controls

```python
from math import factorial, comb
for d in (1,2,3):
    for n in (0,2):
        f = factorial(d+3)
        q = f**80*(n+2)
        assert q*q == f**160*(n+2)**2
        assert q**(d+1) == f**(80*(d+1))*(n+2)**(d+1)
for g in range(1,6):
    gens = set(range(2*g,4*g))
    assert 4*g not in gens and 4*g in {a+b for a in gens for b in gens}
assert comb(2,1) > 1 and (4*1+21,1+5) == (25,6)
```

Return a dependency diagram and three independent verdicts. Mark each link as identity,
proved bound or conjectural historical explanation. Any proposed improvement must retain
the exact field and ε quantifiers of the formula it would replace.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
