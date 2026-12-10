# W12-P05 · Compute the forms height on the three-, four- and five-punctured line

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

For a split puncture divisor Δ of degree n=3,4,5 on ℙ¹ and a further point x, compute
the local balls and the global evaluation in DivisorFormsAt 0 n. Then test each proposed
implication to and from abc, S-unit estimates and the archive's effective subspace bound.

## Begin with the literal objects

`SharpMordellConjecture.lean:391–393` uses all pairwise differences of the split roots.
`SharpMordellConjecture.lean:413–441` defines logarithmic tensors, mass and CanonicalLe.
`SharpMordellConjecture.lean:542–555` and `SharpMordellConjecture.lean:578–594`
quantify over every split, every positive m and good reduction of the entire marked pair.
`SharpMordellConjecture.lean:638–642` specifies the polynomial/difference branch in genus zero.
Read the three-puncture calculation in `attacks/wave-11/fable_w11_full_hindsight_rereview.md:132–167`.
Use F=ℚ first, then a bounded-degree number field. Normalize every height by a stated degree.
Let Δ={0,1,∞} enlarged by λ and then by μ. The evaluation point z is distinct from all of Δ.
A divisor defined over F need only split over E. Retain the original base discriminant.

## Finite and infinite local balls

For the triple, test the lattice P(t)(dt)^m/[t(1−t)]^m with integral coefficients, deg P≤m.
Use valuations over each finite place, including Gauss valuations rescaled into a puncture.
For n=4,5 give the lattice when the sections remain disjoint on a smooth integral model.
Resolve a collision at p where λ approaches 0 and, separately, two nested collisions.
Give the correction in terms of valuations of the differences; justify any necessary blow-ups.
At infinity derive the strict pole-order bound m−1 from integrability of |f|^{2/m}.
On the line compute the dimensions of the regular-off-Δ spaces surviving each local test.
Explain an empty archimedean family and distinguish it from a finite height of zero.
For nonzero evaluations prove that the chosen field permits the required approximation to a supremum.
Real places impose real coefficients; at complex places establish simultaneous conjugation conventions.

## A direct abc implication without a mass estimate

On (ℙ¹;∞;0,a,c) let a+b=c with coprime positive a,b. In the coordinate t the
pairwise differences of 0,a,c give a primitive tuple of height log c, since c is largest.
Prove diffHeight(0,a,c)=log c for ℚ and give the [E:ℚ] factor before normalization.
Every generator with its pole at ∞ is affine in t. Use this and the product formula to test
the full polynomial branch of Pair.DiscLe, including every split polynomial presentation.
Prove the bad set for these four markings is exactly the primes dividing abc using the
cross-ratio or étale marked reduction, including necessity for any smooth marked model.
Read WeilOfDiscs, DiscsOfWeil and DiscMordell at `SharpMordellConjecture.lean:638–658`,
and DiscIsPsi at `SharpMordellConjecture.lean:727–733`. Which comparison is actually
needed to get abc directly from DiscMordell? Derive c≤exp(G(s)) rad(abc)^{1+1/(s+1)}
with g=0 and s≥3; distinguish this from the archive's specified rational abc constant.
Show the map t↦a(t−c)/(c(t−a)) sends the evaluation point to a/c and Δ to {0,1,∞}.
Set a=1, b=N, c=N+1. Now H₃/3=(log N+log(N+1))/3−(log A₃)/2 grows like
(2/3)log N, while the disc height is log(N+1)∼log N. Compute their unbounded gap.
This distinguishes the direct disc statement from any claim of fixed-m equivalence up to O(1).

## Reconstruct the constant

At m=3 on the triple the infinite space is one-dimensional. Start from
A₃=∫_ℂ |t(1−t)|^(−4/3) d²t. Derive A₃=π Γ(1/3)^3/Γ(2/3)^3 with the area measure specified.
Check it independently by a Schwarz–Christoffel triangle or a complex beta integral.
For z=a/b in lowest terms recover H₃=log|ab(b−a)|−(3/2)log A₃.
Track the sign: the positive constant is subtracted from the logarithmic product.
Bound the error in any numerical enclosure; symbolic gamma evaluation alone tests no normalization.
For n=4 test Δ={0,1,−1,∞}; for n=5 test Δ={0,1,−1,2,∞}. Evaluate at z=1/2 and z=3.
Estimate or evaluate the extremal ratios in the first two nonempty degrees in each example.
Vary λ toward 0 and test whether a putative gamma-only constant survives degeneration.
State which extremal spaces are multidimensional, and justify every replacement by a period integral.

## Exact degree and radical controls

```python
from math import gcd, prod
from sympy import factorint
def arch_dim(n,m):
    return max(0, n*(m-1)-2*m+1)
assert [[arch_dim(n,m) for m in (1,2,3)] for n in (3,4,5)] == [[0,0,1],[0,1,3],[0,2,5]]
a,b = 3, 8
assert gcd(a,b) == 1
triple_product = abs(a*b*(b-a))
assert triple_product == 120 and prod(factorint(triple_product)) == 30
for N in (2,17,128):
    differences = (1,N,N+1)
    assert gcd(*differences) == 1 and max(differences) == N+1
    assert (N+1)**3 > N*(N+1)  # cube of disc height factor vs m=3 product
```

## Which abc assertion follows?

At m=3 distinguish a radical estimate for |ab(b−a)| from an estimate for max(|a|,|b|).
Work through the all-m weighted monomials t^i(1−t)^j, with the exponents in the open simplex.
Audit the local submean estimate on a disc: the maximum of a product on a boundary circle
need not be its value at the centre. Supply a valid inequality with explicit loss.
Quantify both ε and the auxiliary simplex weights before claiming slope 1+ε.
At extensions the largest coordinate can vary by place; specify how the local choices glue
or explain exactly where that obstruction prevents a uniform converse.
`AbcInequalityRationals.lean:15–18` and `AbcInequalityRationals.lean:38–40` demand explicit constants.
`AbcInequalityRelative.lean:25–36` has a separate term for the base field.
Prove a quantified equivalence at the strongest level supported: asymptotic slope, effective
constant or literal archive endpoint. Give a separate verdict for each level and direction.
Price any additional bad primes from cross-ratios for n=4,5; track whether taking a sum
of independent three-point estimates changes the leading coefficient.
Translate x+(1−x)=1 in S-units, distinguishing finiteness from a height bound uniform in S.
At `EffectiveSubspace.lean:61–68` the normal can vary with x and the height cutoff is strict.
Construct the required frames, small product, dimension and normal height in each claimed reduction.
If only the rank-two specialization survives, isolate it and identify the remaining quantifier.

Return the n-by-m local/global table, the gamma derivation and a directed implication table.
Give an explicit degenerating configuration or an exact constant budget for each disputed arrow.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
