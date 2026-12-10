# W12-P15 · Does the intrinsic pseudodistance vanish on open K3 surfaces with ADE boundary?

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Work over ℂ with a smooth projective K3 resolution S, a contractible negative-definite ADE
divisor R, its contraction X, and U=S∖R=X_reg. Decide how far intrinsic Kobayashi
pseudodistance d_U vanishes beyond product-Kummer cases. Test arbitrary points of U.

## Which rank and which metric?

Distinguish the Picard rank ρ(S) from the root rank r of the deleted curves.
Use “singular K3” in its Picard-rank-20 sense only when intended; X itself has ADE points.
By the index theorem r≤ρ−1. Test ρ=19 and 20, including r=18 and 19 as admissible.
A rank-20 negative-definite ADE boundary on a projective complex K3 is impossible.
When r=ρ−1 the orthogonal complement in NS⊗ℚ is a positive line; prove that an isotropic
fibre class cannot be orthogonal to every boundary component.
For other ranks test primitive isotropic classes, nef chambers, divisibility and sections.
Having a lattice embedding of an ADE diagram still requires effectivity and contractibility.
For elliptic pencils crossing the boundary count removed *points on the normalization*
of each member, including tangencies, infinitely near points and persistent base points.

`BombieriLangHeights.lean:236–243` defines Chain on a cone and HyperbolicModulo.
Its endpoints are compared up to nonzero projective scaling or both lying in the exception.
If you move from chains of representatives to d_U, prove lifting, projection and endpoint
compatibility for precisely this open surface. Compact vanishing alone leaves this comparison open.
`wiki/pages/06-hyperbolicity-and-H2.md:71–77` records W6-L2's safe representative chains.
Use the known product-Kummer calculation as a control, not as universal input.

## Two explicit noninterchangeable tests

For 4D₄+3A₁ use the double cover w²=xyz(x−y)(y−z)(z−x). Its orbifold Euler number is zero.
A moving family of compact elliptic normalizations covers a dense open; generic members
meet in U. Recover the density and intrinsic chain argument in
`attacks/wave-06/webui_audit_w6_01_04_carbon.md:192–199`.
For 2E₈+A₃ use the double sextic w²=F where
F=y³z³−5x²y²z²+15x⁴yz−8x⁵(y+z)+5x⁶. Its orbifold Euler number is 34/15.
The chart, singularities, line and conic appear in
`attacks/wave-06/webui_audit_w6_01_04_carbon.md:182–190` and
`attacks/wave-11/astra_w11_full_hindsight_rereview.md:47`.
The line y=0 and the conic over z=y meet at [1:0:0:±√5] on X_reg.
They form one zero-distance class. The remaining task is to enlarge it to a dense class
or find an obstruction on this very surface. Keep the two Euler cases distinct.

## Exact restrictions as seeds

```python
from fractions import Fraction as Q
from sympy import symbols, expand
x,y,z,t = symbols("x y z t")
F = y**3*z**3-5*x*x*y*y*z*z+15*x**4*y*z-8*x**5*(y+z)+5*x**6
assert expand(F.subs({x:1,y:0,z:(5-t*t)/8})) == t*t
assert expand(F.subs(z,y)-(x-y)**4*(5*x*x+4*x*y+y*y)) == 0
assert 24-2*(9-Q(1,120))-(4-Q(1,4)) == Q(34,15)
assert 24-4*(5-Q(1,8))-3*(2-Q(1,2)) == 0
```

## From isolated curves to all marked points

Search for pencils of plane curves of low degree with prescribed contact to the sextic.
On each normalized pullback use branch parity and Riemann–Hurwitz to find its genus;
compute the deleted preimage precisely. A rational normalization with ≤2 punctures or a
compact elliptic normalization gives an intrinsic zero-distance family.
An elliptic normalization with a puncture needs a separate argument.
For a moving family prove dominance of evaluation by a Jacobian minor or elimination;
a positive parameter count is only a dimension heuristic.
Prove its general members intersect one another in U or join an existing zero class there.
If their intersections all lie over a deleted singular point, compute the residual intersection.
If a dense class is obtained, prove extension to *every* point by a local distance estimate
and the triangle inequality. Mere Zariski density of a union of different classes is weaker.
Try an étale or quasi-étale cover and show precisely where its open locus maps into U.
For a counterexample prove a positive intrinsic distance between a specified pair, for
example via a genuine holomorphic map onto a hyperbolic target separating them.
An absence of curves of bounded degree obstructs only that bounded construction.

Return a verdict for each worked surface and for the general Picard-rank cases.
Give either an explicit dominating family with connectivity proof, a certified marked
counterexample, or the exact remaining lattice and moving-family obstruction.
Explain separately which archive cone implication follows from the intrinsic result.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
