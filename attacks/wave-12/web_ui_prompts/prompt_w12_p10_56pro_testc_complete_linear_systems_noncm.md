# W12-P10 · Find independent local congruences for complete-linear-system rank drop

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Test whether a source of local congruences forces a global Abel relation before the relation
is known. Compare E₀, non-CM 11a1, and the genus-two Jacobian of 277.a.277.1.
A determinant that records a known zero is the calibration instance.

## Reproduce the calibration exactly

`attacks/wave-11/fable_w11_core_hybrid_shtukas_and_t1.md:73–109` gives the divisor of the
complete-system evaluation determinant, its good-prime valuations and Example 2.4.
Open problem 3 is at `attacks/wave-11/fable_w11_core_hybrid_shtukas_and_t1.md:271–276`.
On E₀: y²=x³−2x take the points (2,2), (9/4,−21/8), (338,−6214).
Clearing the middle row of [1,x,y] by 8 gives the following exact control.
The product of seven good primes exceeds the permanent of the absolute matrix.
The margin is the natural logarithm of the ratio, about +3.076.

```python
from itertools import permutations
from math import prod
from sympy import Matrix, Rational
A = Matrix([[1,2,2],[8,18,-21],[1,338,-6214]])
permanent_abs = sum(prod(abs(A[i,j]) for i,j in enumerate(s)) for s in permutations(range(3)))
modulus = prod((3,5,7,11,13,17,19))
assert A.rank() == 2 and A.det() == 0 and permanent_abs == 223860
assert modulus == 4849845 and Rational(modulus,permanent_abs) > 21
B = A.copy()
B[2,2] = -B[2,2]
assert B.det() != 0 and B.rank() == 3
```

Explain exactly when a prime dividing this determinant comes from a pair collision and
when it comes from S=ΣP_i reducing to O. Check the distinction even at the seven controls.
For S nonzero and x(S)=a/d_S² in lowest terms, derive Σ_good k_p log p ≤ log d_S
when S≡O modulo p^{k_p}. Compare with ½h(x(S))≤ĥ(S)+c_E.
This prices genuine formal-group congruences after pair collisions have been removed.
Compare determinant-size forcing with canonical-height forcing: they are separate budgets.
Prove or correct the equality of valuations after multiplying by ∏d_{P_i}^N.
For repeated points replace plain evaluation by jets, paying all collision multiplicities.

## An experiment that does not build in the answer

Fix a model, a point-generation rule, the chosen primes and a height budget before inspecting
a determinant. Show the inputs of this rule and justify each congruence from independent data.
A condition engineered by choosing the last point as minus the other points' sum is a control.
Charge the information or height spent selecting a residue class, carrying a relation lattice
or searching a coefficient box. Give both a matched nonzero control and an out-of-sample test.
Report discarded primes, bad reduction, denominator factors and actual depths at good primes.
If the method discovers torsion, distinguish detecting torsion from finding a relation among
points whose heights could grow. A positive margin for a nonzero S exposes a normalization error.

## Three independent settings

On E₀ use independent short rational inputs or bounded x-coordinates; include the sign flip
above without altering the prime list. Quantify the advantage left after paying for selection.
On 11a1 use y²+y=x³−x²−10x−20. Its ℚ-points have rank zero and torsion of order five.
Use a rational torsion triple as a control. For a genuine height test work over an explicit
extension and prove nontorsion for the selected point, or give a scope-limited torsion verdict.
One starting point has x=0, y=(−1+√(−79))/2. Determine its order before treating it as such.
Replace rational prime norms by residue norms and divide degrees consistently over extensions.
Use local heights or proven intervals for ĥ and c_E; a rounded database height is insufficient.

For 277.a.277.1 use y²+(x+1)(x²+1)y+x²+x=0, based at (0,0).
Construct a complete linear system of known degree and dimension by Riemann–Roch.
Translate rank loss into H⁰(L(−ΣP_i))≠0. In genus two this generally detects a theta
translate, not automatically the identity in the Jacobian. Identify the translate precisely.
Use degree-zero divisor classes or reduced Mumford coordinates, state which theta height
controls proximity, and count vertical and diagonal components of the determinant divisor.
Use a hyperelliptically conjugate pair as the known-relation control and a genuinely
independent divisor as the test. Account for any equivalence D∼D′ used to choose the inputs.

## Compare with archive-style estimates

`EffectiveSubspace.lean:33–40` defines the local product and independent frames;
`EffectiveSubspace.lean:61–68` returns a short normal under a strict height premise.
If importing that premise, identify which congruences it explains independently and which
data were already paid for in the height. The subspace statement itself is a hypothesis.
State the smallest explicit modulus or height margin that would settle a new input.
## Three-Pillar Unification Test

Define one underlying object over ℤ or interpreting Spec ℤ from which three distinct
operations can actually be constructed. Retain H3: common geometric language can support
different proof methods. Price any additional structure supplied to one of the operations.
1. Recover the complete-system congruence and the marked IsDisc/IsPsiHeight or abc
slope 1+ε. Show the independent local constraint in the selected data, if there is one.
2. Derive residue Frobenius on the SAME object and a second Stepanov-style multiplicity
construction sensitive to signed traces at scale √x. Specify the auxiliary functions,
multiplicity gain, independent conditions and comparison norm. Separate an individual
complete-system determinant from a signed sum over primes. Test splitting/inertia on a
nontrivial character. `ArtinHolomorphy.lean:27–51` requires the Euler factor on inertia
invariants and entire continuation; `ExtendedRiemannHypothesis.lean:8–12` fixes
a critical-line zero condition for (s−1)ζ_F(s). Give each analytic endpoint its own proof obligations.
3. Give a mixed-characteristic absolute-shtuka realization of the same local data: leg,
period space, modification and identification away from it. Identify a comparison map
back to an evaluation lattice, and state which integral structure survives forgetting the leg.
A published construction or explicit example should test each bridge. A conjectural global
inequality stays open even if each local functor exists. Give a shared-object verdict
separate from the empirical success or failure of a congruence source.

Deliver a three-model evidence table, a reproducible independent selection rule and a proof
or obstruction for the forcing inequality. Separate the curve case from the theta-divisor case.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
