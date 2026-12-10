# W12-P08 · Identify the log-orbifold theorem behind the real boundary weight

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Recover the strongest theorem that actually gives the piecewise ρ in the surface inequality.
Then test whether an arithmetic-surface theorem over Spec ℤ has the very same hypotheses,
metrics and local coefficients. Identify the first unmatched term in any proposed match.

## The three arithmetic objects

`BogomolovMiyaokaYau.lean:162–187` defines mass-scaled integrals, the determinant-one
infimum, wedgeIndex and detDegree. The sum in detDegree runs over complex embeddings.
`BogomolovMiyaokaYau.lean:211–233` defines a geometric node with a positive thickness.
`BogomolovMiyaokaYau.lean:238–251` defines ν as a model infimum of counts and τ as the
real infimum of {2g−2} together with ρ evaluated at Σ 1/b on each admissible model.
δ uses Σ b log N, with the thickness upstairs. Track the different weights.
`BogomolovMiyaokaYau.lean:280–288` binds κ as a real variable, specified by two determinant
degrees at volume scale 2, divided by [E:F]. It is not a freestanding archive definition.
Transcribe all four bounds and note where ε is inside a prime sum or multiplies the discriminant.

## Four primary comparisons

Locate the specific theorem, statement and hypotheses in each of these bibliographic records.
The DOI identifies the work; supply the theorem or page used and the actual formula.
- Logarithmic orbifold Euler numbers of surfaces with applications (10.1112/S0024611502013874).
- The maximal number of quotient singularities on surfaces with given numerical invariants
  (10.1007/BF01456083).
- Einstein–Kähler V-metrics on open Satake V-surfaces with isolated quotient singularities
  (10.1007/BF01455566).
- On the Euler number of an orbifold (10.1007/BF01453575).

For each record identify which of the local Euler formula, slope inequality, real-weight
extension or uniformization theorem it actually proves. A bibliographic resemblance is insufficient.
Distinguish a theorem for cover coefficients 1−1/e, e integral, from one for rational or real
boundaries and from a limiting argument. If using density, prove continuity and admissibility.
Check log canonical versus klt hypotheses, positivity of the log canonical divisor, and the
singularities of the *total space*, not just the crossing of two branches in a smooth chart.

## Local calculation and minimization

In a singular fibre with local equation xy=t^b identify the cover by a smooth chart,
the group action and its order. Compute the contribution from the punctured branches and
the node with boundary 1−u on both branches. Obtain u²/b or a corrected local weight.
Check b=1 and b>1, a self-node and conjugate branches as geometric points.
Compute the cross term K_X·F_i, F_i² and the open-fibre Euler characteristic.
Derive J(u)=(2g−2)(1−u)+3s u² with s=Σ 1/b. Test the endpoints and the critical point.
For s=0 use the literal branch; handle g≥2 and state the range in which you claim an envelope.
Relate e=1/u≥1 to a weight parameter. Test g=2, s=1/2 to distinguish real and integer optima.
For base genus 0 or 1 verify global nefness for the simultaneously chosen coefficients.
If a base change repairs nefness, compute its ramification and local weights before descending.
Compare the resulting proof with `attacks/wave-11/fable_w11_full_hindsight_rereview.md:169–185`
and the base-change motivation in `attacks/wave-11/fable_w11_core_hybrid_shtukas_and_t1.md:157–163`.

## Arithmetic transfer

Start from the arithmetic Noether and determinant-of-cohomology formulas in the metrics
specified by each source. Write all analytic torsion, discriminant and vertical terms.
Compare the m=1 L² volume with the m=2 L¹ determinant infimum from the archive.
Determine which metric comparison would replace a geometric identity for ω².
Identify existence of a stable model over E separately from the local model infimum over F.
Explain whether taking τ prime by prime is justified by a simultaneous arithmetic inequality.
Test a single thick node and two coprime thicknesses; price the cost of changing the base.
A theorem conditional on an arithmetic BMY or on Vojta gives a conditional implication.
For any unconditional arithmetic theorem claimed to match, exhibit its statement number and
a normalization-preserving substitution that yields all coefficients in one of the four bounds.

## Can arithmetic adjunction supply the marked bridge?

Use the capacitary construction in *Analytic Curves in Algebraic Varieties over Number Fields*
(DOI 10.1007/978-0-8176-4745-2_3). Give its local Green-function metric and its dual on
the marked cotangent line. Normalize signs and test an actual archimedean disc and a Gauss disc.
Compare the capacitary norm to `SharpMordellConjecture.lean:47–60` including the coefficient
window. Price the passage to the single family and presentation of IsPsiHeight at
`SharpMordellConjecture.lean:604–614`; DiscIsPsi is at `SharpMordellConjecture.lean:727–729`.
Compute the adjunction metric for a section through a smooth point near a thick node.
Which diagonal self-intersection and Green term can the formula recover? Does it control
the independent determinant difference κ and a real boundary weight? Give the exact bridge
or an example distinguishing the two uses of the arithmetic surface.
Retain H3, a common arithmetic geometry in which section and volume estimates can use different theorems.

## Exact real-weight control

```python
from fractions import Fraction as Q
def J(g,s,u):
    return (2*g-2)*(1-u)+3*s*u*u
s = Q(1,2)
assert J(2,s,Q(2,3)) == Q(4,3)
assert J(2,s,Q(1)) == Q(3,2) and J(2,s,Q(1,2)) == Q(11,8)
assert Q(4,3) < Q(11,8) < Q(3,2)
assert J(2,Q(1),Q(1,3)) == Q(5,3)
```

Return a theorem-to-term table and an independent derivation. Name the precise geometric
theorem proved, the arithmetic theorem found or still missing, and a falsifiable test of
the proposed arithmetic bridge. Keep the elementary minimization verdict distinct.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
