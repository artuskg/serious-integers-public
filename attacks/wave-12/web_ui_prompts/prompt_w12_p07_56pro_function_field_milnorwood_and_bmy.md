# W12-P07 · Test both root inequalities on curves over a complex function field

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Build a Frobenius-free function-field proof, or locate its first false or missing lemma,
for both the marked height bound and the surface volume bound. Use the same base curve B
for both calculations. Work in characteristic zero and state the dictionary to the archive.

## Two targets

`SharpMordellConjecture.lean:56–64` and `SharpMordellConjecture.lean:377–383` give the
existential disc field, exceptional finite set and the slope 1+ε.
`SharpMordellConjecture.lean:306–310` asks separately for FormsLe after every finite extension.
`SharpMordellConjecture.lean:611–626` defines the ψ comparison and normalized conductor.
`BogomolovMiyaokaYau.lean:242–251` gives ν, ρ, τ and the thickness-weighted node sum.
`BogomolovMiyaokaYau.lean:280–288` compares κ and δ to a base discriminant and local weights.
The proposed geometric derivation is at `attacks/wave-11/fable_w11_full_hindsight_rereview.md:169–185`.
These files quantify over number fields. Define your function-field propositions explicitly;
an analogy earns a proof verdict only for an inequality with specified hypotheses.

## Sections and multisections

Let f:X→B be semistable with smooth generic fibre of genus g and B smooth of genus q.
For a section P through the smooth locus compute deg P*ω_{X/B}=−P² by adjunction.
For other marked sections D, compare deg P*ω_{X/B}(D) with the ψ-line on the stable pair.
Account for section collisions, subsequent blow-ups and the conductor of the pair.
Write down the circle bundle, monodromy representation and bounded Euler class that give
the closed-base Milnor–Wood inequality. Fix the normalization of the Euler number.
For punctured B choose the boundary trivializations or rotation terms and prove their cost.
For a multisection normalize it over B, keep its degree, and charge precisely the ramification
of that cover by Riemann–Hurwitz. Separate ramification over good and removed fibres.
Check that a single discriminant/different is enough after dividing out the extension degree.
Explain how a ψ-degree controls the archive-style product of local disc radii.
Construct function-field disc representatives or name the necessary comparison theorem.
Compare forms via their dualizing lattice and evaluation. Specify how an archimedean mass
is replaced or retained in your analogue and where the characteristic-zero comparison ends.
Report separate verdicts for ψ, DiscHeightAt, and the all-m, all-extension HeightWith analogue.

## Capacitary comparison for the marked cotangent line

Test the capacitary metric of *Analytic Curves in Algebraic Varieties over Number Fields*
(DOI 10.1007/978-0-8176-4745-2_3). Construct the metrized tangent or cotangent at P from
pointed analytic neighbourhoods and a Green function. Fix the sign by rescaling a coordinate disc.
An IsDisc witness is a bounded-coefficient expansion. Prove a comparison with the conformal
or nonarchimedean capacity of a genuine neighbourhood, in both directions if possible.
Apply arithmetic adjunction to the section. Track the vertical intersection and the
archimedean regularization, then identify the resulting adelically metrized ψ-line with
IsPsiHeight or state the uniform O(1) comparison still owed for DiscIsPsi.
Test a constant family with moving section and a degenerating nodal family, with the same metrics.
The shared geometric language hypothesis H3 allows this route and the volume inequality
to have different proofs. Identify their common object and the extra theorem for each.

## Optimize the surface bound on the same fibration

At a node xy=t^b put s_i=Σ_j 1/b_ij in its fibre. Compare δ=Σ b_ij with Σ s_i.
For weights 0<u_i≤1 put D=Σ(1−u_i)F_i; compute (K_X+D)² and the orbifold Euler number.
Track the smooth fibre strata and the quotient singularities including self-nodes.
Identify the conditions of log canonicity, projectivity and nefness for *all* chosen weights.
If weights are coupled, minimize over the permitted joint region before summing minima.
Derive or correct ω_{X/B}²≤(2g−2)(2q−2)+Σ_i ρ(g,s_i).
Use geometric determinant-of-cohomology for m=1 and m=2. State the boundary term that
enters their difference, then compare with the archive's mass-normalized determinant.
Test the two δ inequalities separately using a slope inequality with its stated hypotheses.

## Two computable benchmarks

First take C×C→C with g(C)≥2 and the diagonal section, then take a constant section.
Compute ψ and the relative canonical square for both. This detects an incorrect sign
or a spurious need for variation in the section inequality.
Next take a generic pencil of curves of bidegree (2,g+1) on ℙ¹×ℙ¹ for g=2 and g=3.
Blow up all simple base points. Prove generic transversality, a single node in each singular
fibre and absence of reducible fibres, or specify an explicit pencil verifying these claims.
Use an exceptional section and a multisection that you specify. Count its marked bad values.
Report the terms of both inequalities, the optimized weights and all slacks.
Repeat after a ramified cover so that at least one local node has thickness greater than one.
Test admissibility for the rational base q=0, especially any independently minimized weights.

## Exact surface bookkeeping starter

```python
from fractions import Fraction as Q
def pencil(g):
    basepoints = 4*(g+1)
    e_surface, K2 = 4+basepoints, 8-basepoints
    nodes = e_surface-2*(2-2*g)
    relative_K2 = K2+8*(g-1)
    u = min(Q(1), Q(g-1,3))
    J = (2*g-2)*(1-u)+3*u*u
    return nodes, relative_K2, u, -2*(2*g-2)+nodes*J
assert pencil(2) == (20,4,Q(1,3),Q(88,3))
assert pencil(3) == (28,8,Q(2,3),Q(200,3))
```

Return the function-field theorems with the admissible boundary range, the two numerical
benchmarks and the exact missing arithmetic step. Treat an ineffective constant and the
archive's explicit tower separately. A counterexample should specify the fibration and mark.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
