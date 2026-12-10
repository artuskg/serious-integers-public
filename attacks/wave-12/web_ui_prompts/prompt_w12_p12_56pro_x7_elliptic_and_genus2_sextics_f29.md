# W12-P12 · Classify degree-seven space curves by their Picard classes

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Extend the complete degree≤6 classification on X₇: ΣX_i⁷=0 to integral nonplanar curves
of degree seven over an algebraic closure. Cover *all* geometric genera. The primary method
here is the integral line lattice and effectivity. The rational parametrization sieve is independent.

## The supplementary theorem and release boundary

Use the original research pin above for the archive and the mod-29 sieve. The one newer
input is `attacks/wave-11/fable_w11_x7_nodal_sextics.md` at
`f3ca3093023bdca977f7f3d184bda1ae9961954e`. Its classification is a theorem with exact
finite computations; extending it past degree six requires new geometry.
`attacks/wave-11/fable_w11_x7_nodal_sextics.md:111–125` gives e₂=s e₁²,
e₃=(2s−1)e₁³, 7s³−7s²+1=0 with e_i elementary symmetric in the four coordinates.
The 3·343 diagonal translates are the 1,029 smooth genus-four nonplanar sextics.
`attacks/wave-11/fable_w11_x7_nodal_sextics.md:153–165` includes the algebraic closures
in characteristics 29, 71 and 113. Elliptic and genus-two space sextics are already excluded.
At 29 their 1,029/7=147 projections have 54 smooth affine points each. The 441 collinear
contact survivors have another origin. Compare `attacks/wave-11/astra_w11_x7_pa4_and_p29_sieve.md:62–84`
with `attacks/wave-11/fable_w11_x7_nodal_sextics.md:199–208`.
`FourTermEquation.lean:22–27` is an arithmetic height statement with general coefficients.

## Rebuild the integral search in degree seven

Write H for the plane class; L_{i,a,b} are the 147 lines from the three coordinate pairings,
x_p=−ζ^a x_q and x_r=−ζ^b x_s. Set G=(L·L′) and m_L=C·L.
Use `attacks/wave-11/fable_w11_x7_nodal_sextics.md:32–56` for the exact lattice and relations.
The integral generation input is stronger than rational rank 91. Show exactly where it enters.
For d=7 require m≥0, row and column sums 7 in each pairing, and sum 14 on each special quadric.
Impose m∈Gℤ¹⁴⁷, then recover C² from the class. Modulo 7, an entry 7 and an entry 0 coincide.
Retain both integral lifts until the plane sums and integral Smith conditions decide between them.
An integral nondegenerate septic has 0≤p_a≤6 and C²=2p_a−23≤−11.
For each feasible p_a determine the square and separate it from the geometric genus.
Check all intersections with the known quartic, sextic and line classes. On distinct integral
curves these are nonnegative. Negative intersection with a known effective curve can eliminate a class.

## New stabilizer cases at d=7

For each pairing let H_i be the order-seven group scaling the first pair of coordinates.
Put T_i=Σ_{L∈pairing i} binom(m_L,2). The linear translate identity applies in any degree.
`attacks/wave-11/fable_w11_x7_nodal_sextics.md:59–76` explains the two arguments using d<7.
At a vertex two vanishing coordinates can now give order exactly seven for a linear section.
Classify equality on the normalization; a hyperplane can have divisor 7P without containing C.
An invariant hyperplane section can also be a free orbit of length seven.
Pair the translate identity with C. The sum over its six nonidentity translates is
72−2p_a−2T_i. If the stabilizer is trivial this gives T_i≤36−p_a.
If C is invariant, the same sum is 6C² and requires T_i=105−7p_a. Check both formulas.
For an invariant negative class justify invariance of its unique integral representative.
Compute fixed branches and the quotient genus using 2g−2=7(2g′−2)+6b in tame characteristic,
where b counts fixed points on the normalization. A vertex can support several branches.
Test all possible stabilizers simultaneously. Include a plane section as an excluded-scope
control: the class H has p_a=15, square 7 and all incidences one.

## Exact starter for admissible branches

```python
from math import comb
assert comb(13,6) == 1716  # length-seven rows of weight seven
assert 3*7**3 == 1029 and 1029//7 == 147
assert [r for r in range(29) if (7*r**3-7*r*r+1)%29==0] == [2,7,21]
for pa in range(7):
    square = 2*pa-23
    fixed_cost = 105-7*pa
    assert 72-2*pa-2*fixed_cost == 6*square
    assert fixed_cost > 36-pa
pairs = {(g,h,b) for g in range(7) for h in range(3) for b in range(8)
         if 2*g-2 == 7*(2*h-2)+6*b}
assert {g for g,h,b in pairs if b==0} == {1}
```

## From finite vectors to actual curves

Enumerate by arithmetic genus and stabilizer, with the 0/7 lift, full lattice check and
monomial symmetries. Give orbit weights, completeness argument and a second count of at
least one nontrivial stratum. Bound the remaining search before using any nonexhaustive filter.
Use the d=6 spectrum and 1,029 known incidences as positive controls; keep plane classes apart.
For surviving classes, attempt explicit curve construction. On a smooth containing quadric
test bidegrees (1,6),(2,5),(3,4) and the residual in (7,7); also handle quadric cones
and classes off quadrics. A lattice vector never certifies effectivity by itself.
For each actual orbit supply equations, degree, normalization genus, smoothness, number of
distinct images and minimal field evidence. Compare characteristic zero with 29 and 71;
equality of numerical lattices need not imply equality of effective integral representatives.
Return a census by genus with separate columns for impossible, numerical only and realized.
If full enumeration remains open, give a verified subcase, its denominator and a resumable
description of the unexamined classes. Negative square alone proves neither existence nor genus.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
