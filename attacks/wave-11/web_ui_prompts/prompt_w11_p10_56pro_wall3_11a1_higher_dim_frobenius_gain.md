# W11-P10 · Does a higher-dimensional correspondence buy ordinary-prime gain on 11a1?

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin a1f8204efc9bc85090e2a433366e53f8a6cf302a.
TAR SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
Archive lines refer to statements_only.tar, extracted under statements_only/statements_only/.
Wiki v14 covers B01–B244. Gate-B audits #21 and #22 bring the module census to 72/72.
Wiki v14 evidence at wiki/pages/10-verified-building-blocks.md:1143–1147, 1291–1293 and 1364–1370.

Test E×E, Sym²(E), X₀(11) and Tₚ for a genuine ordinary-prime jet gain on E=11a1:
y²+y=x³−x²−10x−20. Cover every good ordinary p≤500 and price the carrying height. A trace
detector and a positive valuation of a numerator have different comparison lattices.

## Baseline and exact observable

B182, B213, B226–B227 give height-one blindness, signed traces and the supersingular control.
For a one-dimensional formal direction of height h the envelope gain is
γ(p,h)=1/(p−1)−1/(pʰ−1). Thus γ(p,1)=0 and γ(p,2)=p/(p²−1). At good primes ≤1200 the
supersingular set is {2,19,29,199,569,809}.

Its partial sum Σ p log(p)/(p²−1) is approximately 0.7797769981. This uses natural logs. Use p ∣ aₚ
for supersingularity over 𝔽ₚ, including p=2,3. Exclude the multiplicative prime 11. In
the parameter t=−x/y write ω=Σ cₙtⁿ⁻¹dt. At p=5,7 the traces are 1,−2. The congruence
c_{p²}−aₚcₚ+p≡0 mod p² uses cₚ≡aₚ mod p in these controls.

In the Honda q-coordinate the differential is Σ aₙqⁿ⁻¹dq, with coefficients from q
Π_{n≥1}(1−qⁿ)²(1−q^(11n))². Integrality of the coordinate was checked through q^140.
ExtendedRiemannHypothesis.lean:8–12 is a statement on Dedekind zeta functions. These elliptic
Frobenius calculations are tests of a proposed mechanism on the named curve.

## Define and compare four realizations

For each p write α+β=aₚ, αβ=p. Work in a specified integral crystalline lattice, with a
unit-root split justified to the precision used. A rational change of basis has a determinant
cost.

1. E×E. Give the four H¹ eigenvalues and the six on ∧²H¹. Split the two height-one connected
formal directions at an ordinary prime. Give the dimension and total height of their product. Test a mixed
jet such as a polarized cross derivative on the two factors. Normalize divided powers.

2. Sym²(E) as a variety. Use its Abel sum to Pic²(E) and the ℙ¹ fibres to compute its
cohomology. Compare with Sym² H¹(E), whose three eigenvalues are α²,p,β². Compute both
representations explicitly, identify a geometric map onto the tested direction and charge any
dividing scalar.

3. X₀(11). With the cusp as origin identify the optimal elliptic curve and its invariant
differential. Track the q-coordinate through the identification, including scaling and
denominators. Establish whether a proposed extra independent direction survives after pullback
to E. Check cusp and smooth loci separately.

4. The Hecke correspondence Tₚ with its two degeneracy maps. At good p analyze Frobenius and
Verschiebung components and the identity F+V=aₚ on E. Track p+1 branches or their trace
weight. Test the antisymmetric or off-diagonal part on the same lattice and metric as the
normalization.

## Exact prime census

```python
from sympy import primerange
def trace(p):
    if p == 2:
        return p-sum((y*y+y-x**3+x*x+10*x+20)%p == 0 for x in range(p) for y in range(p))
    squares = {k*k%p for k in range(p)}
    def chi(a):
        return 0 if a%p==0 else (1 if a%p in squares else -1)
    return -sum(chi(1+4*(x**3-x*x-10*x-20)) for x in range(p))
tr = {p:trace(p) for p in primerange(2,1201) if p!=11}
assert [p for p,a in tr.items() if a%p==0] == [2,19,29,199,569,809]
assert (tr[5],tr[7]) == (1,-2)
assert sum(p<=500 and a%p!=0 for p,a in tr.items()) == 90
```

Extend the census with the ordinary unit root of X²−aₚX+p modulo p³ and the companion root.
Compare two approaches to each trace using point counts and the q-product or exact Hecke
recursion. Compute mod p and p² jet data with a stated cutoff n. At small primes explicitly
reach n=p².

For larger p use a proved recurrence or a certified closed formula. Mark sampled higher
degrees as such. Compare primitive jets with vₚ(n!) or the multi-index factorial. Binomial
factors from symmetrizing need a consistent integral basis, especially at p=2. Test a
unimodular coordinate change as a control.

## What would yield net gain?

Specify a map from each proposed direction to the elliptic arithmetic target and its kernel.
For one fixed test determinant list D from forced divisibility, M from clearing, primitive
covolume V₀, and an independently bounded archimedean height H. Compare log D+log V₀ with
H+log M.

Price projector denominators, field norms, degree of the correspondence and coefficients used
to extract aₚ. Publish costs as exact integers or rational powers before logs. Certify
comparisons by clearing exponents. Separate a positive Frobenius slope from improved
denominators of the actual section jets.

For a negative result prove a general invariance or factorization on the defined class of
constructions. Return a reproducible 90-prime table with four construction columns, highest
tested precision, gain, carrying cost and signed trace. If data are too large display the full
table through deterministic code.

Give the first new strict inequality, or the exact rank, basis index or target projection
consuming it.

## Return contract

Pure-Mathematical Filter Rule. Reject a route only by a contradiction, counterexample
or proved obstruction with stated hypotheses. A timeout or missing library leaves it OPEN.
DO NOT write uncompiled Lean. Give mathematical proofs and executable Python/SymPy only.
Use PROVED / COMPUTED / REFUTED / OPEN for each conclusion. State hypotheses for PROVED,
the exact domain and replay for COMPUTED, a witness for REFUTED, and the first gap for OPEN.
Label unexecuted code as such. Include the input, checks and exact output of executed work.
