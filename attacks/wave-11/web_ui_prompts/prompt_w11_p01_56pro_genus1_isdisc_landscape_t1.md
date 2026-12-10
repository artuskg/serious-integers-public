# W11-P01 · How large can a complex elliptic disc be?

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin a1f8204efc9bc85090e2a433366e53f8a6cf302a.
TAR SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
Archive lines refer to statements_only.tar, extracted under statements_only/statements_only/.
Wiki v14 covers B01–B244. Gate-B audits #21 and #22 bring the module census to 72/72.
Wiki v14 evidence at wiki/pages/10-verified-building-blocks.md:1376–1382.
The 11a1 control is at attacks/wave-11/w11_batch1_preflight_astra.md:149.

Decide T1 on E₀: y²=x³−2x. Let μ* be the supremum of |μ| over admissible complex charts. Is
(μ*)⁴>5/2? Compare its exact feasible region with 11a1 and the equianharmonic curve y²=x³−1.
The target is a certified lower witness or an unrestricted upper obstruction.

## What counts as a disc

SharpMordellConjecture.lean:44–50 defines IsPointedCurve and IsDisc. Use A, the Laurent
expansions of functions regular off O, in t=−x/y. The algebra map must preserve ord(f) and
multiply its leading coefficient by μ^ord(f). For k=2,3,4 its image span must contain a monic
order −k series with every coefficient of modulus ≤1.

Allow lower-pole additions to each witness, including a constant. Bounding x alone loses this
freedom. SharpMordellConjecture.lean:56–60 defines HeightLe using one number-field extension,
place-dependent scales, almost-everywhere unit finite radii and the negative weighted log sum.

The complex optimization also allows coefficients in ℂ. State what descends to a number field.

## Controls to reproduce

B229–B230 give |μ|⁴|c₄|≤529, improved to 256 with inversion symmetry and 240 with order-four
symmetry. On E₀, c₄=96, Δ=512. Its real witness has μ⁴=1199/500. Thus the unrestricted complex
radius lies between (1199/500)^(1/4) and (529/96)^(1/4). The order-four-equivariant ceiling is
(5/2)^(1/4).

For a useful seed set z=μs/u(s) in the formal logarithm coordinate, dz=dx/(2y). The real
witness uses u₀=1 and 10⁴ times its successive ten coefficients equal to
(−382,−671,1822,249,−418,520,651,−228,345,−547). Put U=μ²℘(z), V=−μ³℘′(z)/2. Take U,
V−0.2338U, U²−0.4693V−0.2570U, each with its constant coefficient removed. The decimals are
exact rationals.

Recheck the seed, or start from the linear witness μ⁸=15/4. Distinguish z from t throughout.
For 11a1 use y²+y=x³−x²−10x−20, c₄=496, Δ=−11⁵. A verified initial bracket is
3/16≤μ*≤(529/496)^(1/4) in its t-coordinate. For y²=x³−1, j=0, c₄=0, Δ=−432. Its complex
multiplication ring is ℤ[ζ₃].

Develop a nonvacuous c₆ or discriminant obstruction there and test order-six symmetry.

## Exact search and certificate

Search substitutions t↦μs+Σ(aⱼ sʲ) for 2≤j≤25 with algebraic complex coefficients. If using z
instead, convert to t and state whether degree 25 bounds the actual chart or its jet.
Normalize a phase using rotation of s and keep independent complex coefficients after that
choice.

Test inversion-equivariant, real asymmetric and genuinely complex asymmetric ansätze
separately. Parameterize monic witnesses by the triangular bases of L(2O), L(3O), L(4O).
Search with floating arithmetic if helpful, then round to Gaussian rationals or isolated
algebraic numbers.

Compare |w|²≤1 exactly. Supply even the coefficients that attain equality. Use rational series
reversion, the curve equation or the differential equation for ℘ to verify the jet. Here is a
rational calibration of the lower control for 11a1.

```python
from fractions import Fraction as Q
r, b = Q(1, 4), Q(5, 4)
move = r**2*b + (r**3+10*r**4)*b**2 + 20*r**6*b**3
lip = r**2 + 2*(r**3+10*r**4)*b + 60*r**6*b**2
assert move == Q(11345, 65536) < r and lip == Q(3639, 16384) < 1
assert Q(16, 9)*Q(3, 4)**2 == 1
```

Here V=(−1/y)/t³ solves V=1−t²V+(t³−10t⁴)V²−20t⁶V³ on |V−1|≤1/4. After t=3s/16 the normalized
numerators are V⁻¹,V⁻¹,V⁻² and their linear terms vanish. For each new chart prove holomorphy
of every pole-cleared numerator on |s|≤R with R>1. Bound zeros of denominators and preimages
of period poles on that whole disc.

Give a rational or outward-rounded enclosure M on |s|=R and an N with M/R^(N+1)≤1. Report R,
M, N and the exact maximum over the remaining finite coefficients. A finite jet with slack
supplies a search lead. It requires a tail or admissible completion. For upper bounds
eliminate finite coefficients as necessary conditions on arbitrary formal charts.

Excluding all polynomials in a chosen family establishes only that restricted ceiling.

## Height and decision

For E₀ the maximal finite radius at 2 is 2^(3/4) after extension and is 1 at odd primes. The
known disc-height bracket is [−log(529/96)/4−3log(2)/4, −log(1199/500)/4−3log(2)/4]. In the
stable period convention h_Fal(E₀)≈−1.310533 and h_Fal(11a1)≈−0.308010. Give a bound for each
h_disc−h_Fal with explicit periods, differential and field normalization.

For j=0 treat the bad places 2 and 3 explicitly or retain their contributions symbolically.
Tabulate each radius bracket, symmetry, tail method and height consequence. Attempt a
four-digit enclosure for E₀. Crossing 5/2 and locating the supremum are separate results. If
T1 stays open, give the first binding coefficient, its allowed phases and the best certified
bracket.

## Return contract

Pure-Mathematical Filter Rule. Reject a route only by a contradiction, counterexample
or proved obstruction with stated hypotheses. A timeout or missing library leaves it OPEN.
DO NOT write uncompiled Lean. Give mathematical proofs and executable Python/SymPy only.
Use PROVED / COMPUTED / REFUTED / OPEN for each conclusion. State hypotheses for PROVED,
the exact domain and replay for COMPUTED, a witness for REFUTED, and the first gap for OPEN.
Label unexecuted code as such. Include the input, checks and exact output of executed work.
