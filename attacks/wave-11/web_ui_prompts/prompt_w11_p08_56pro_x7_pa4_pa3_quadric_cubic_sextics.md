# W11-P08 · Arithmetic genera four and three on the Fermat septic

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin a1f8204efc9bc85090e2a433366e53f8a6cf302a.
TAR SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
Archive lines refer to statements_only.tar, extracted under statements_only/statements_only/.
Wiki v14 covers B01–B244. Gate-B audits #21 and #22 bring the module census to 72/72.
Wiki v14 evidence at wiki/pages/10-verified-building-blocks.md:1424–1438.
The remaining genus and incidence ranges are at attacks/wave-10/astra_w10_x7_sextics_c2_c4_nodal.md:95–112.

Over the algebraic closure of ℚ, exclude or construct a nonplanar rational sextic C on X₇:
ΣXᵢ⁷=0 with pₐ(C)=4 or 3 and trivial monomial stabilizer. Work on containing surfaces. The
sought output is a characteristic-zero geometric obstruction or an exact example.

## Inherited constraints

FourTermEquation.lean:22–37 bounds heights of number-field points off the pair-cancellation
lines. B240–B244 give independent geometric constraints. All nonplanar integral curves of
degree ≤5 are excluded. Surviving rational sextics are immersed with 24 simple disjoint
coordinate zeros.

Their stabilizer in the geometric monomial symmetry group is trivial in characteristic zero.
Set m_L=C·L on X₇ for each of its 147 lines and T=Σ_L binom(m_L,2). The 147 lines are the
three pairings Xᵢ+ζXⱼ=Xₖ+ξXₗ=0, ζ⁷=ξ⁷=1. The lower bound is T≥79−7pₐ. Each pair projection to
ℙ¹×ℙ¹ bounds its own sum by 25−pₐ.

Thus 51≤T≤63 for pₐ=4 and 58≤T≤66 for pₐ=3. Also Σm_L=126 and C²=2pₐ−20. Prove any additional
inequality on the image curve, with local intersection multiplicities. Its normalization is
ℙ¹, so total δ=pₐ. Immersion still allows smooth tangent branches or several branches meeting
at one point. Enumerate allowed δ profiles before restricting to nodes.

## Genus four: classify the quadrics

Adjunction on the smooth septic gives a Gorenstein curve. Compute h⁰(O_C(2)) by duality and
compare with ten quadrics in ℙ³. Establish quadric containment for all admissible
singularities. Two independent quadrics without a common plane intersect in degree four. Use
integrality and nonplanarity to deal with reducible, nonreduced or nonunique containing
quadrics.

On a smooth quadric write C of bidegree (a,b). Impose a+b=6 and (a−1)(b−1)=4. Treat the full
(3,3) system in arbitrary orientation relative to the Fermat coordinates. On a rank-three
quadric use its resolution ℱ₂ with section S²=−2, fibre f and H=S+2f. For D=aS+6f compute D·S
and pₐ(D). Allow extra δ at the cone vertex after contraction.

Prove the Cartier/class-group claim needed for a complete intersection with a cubic, including
at the vertex. Try the ideal membership identity ΣXᵢ⁷=Q A₅+G₃ B₄ with deg(A₅,B₄)=(5,4). The
residual divisor has class 2H−C on X₇. Compute its intersections and possible line components.

Identify a constraint that uses the Fermat equation. A general complete intersection of type
(2,3) has the same Hilbert polynomial. Keep singular complete intersections in the
calculation.

## Genus three: with and without a quadric

On a smooth quadric test (2,4) and the ruling interchange. Decide whether a cone can have the
required Hilbert polynomial by computing the class of a degree-six prime divisor. Off all
quadrics, h⁰(O_C(3))=16 implies at least four independent cubics through C. Test whether their
Hilbert–Burch resolution is 0→S(−4)³→S(−3)⁴→I_C→0.

Prove the needed vanishing and saturation from the hypotheses. Include any residual non-ACM
case. Build the 3×3 minors of a 4×3 linear matrix in ambient coordinates and impose ΣXᵢ⁷∈I_C.
A reducible, singular or nonnormal containing cubic is possible. Preserve it unless proved
impossible.

On a smooth containing cubic try the blowup basis of the plane at six points, with explicit
degree, adjunction and effectivity conditions. Compare the resulting linear systems to the
septic cut.

## A finite exact calculation attached to the geometry

```python
from math import comb
for pa,expected in ((3,(58,66)),(4,(51,63))):
    assert (79-7*pa,3*(25-pa)) == expected
    print(pa,[(a,6-a) for a in (1,2,3) if (a-1)*(5-a)==pa])
    for n in (2,3):
        h = 6*n+1-pa
        print("degree",n,"kernel dimension at least",max(0,comb(n+3,3)-h))
assert [(a,-a*a+6*a-5) for a in (1,2,3)] == [(1,0),(2,3),(3,4)]
```

Choose one elimination that removes a full positive-dimensional stratum. For instance, if L is
a Fermat line outside the containing quadric, prove m_L≤2. Classify lines inside it by ruling.
Use the 42 intersections per pairing to bound the number of tangent or bisecant Fermat lines.

Alternatively parameterize the two rulings by coprime binary forms of the correct degrees and
allow an arbitrary invertible change from Segre coordinates to the four Fermat coordinates.
Impose the septic as a binary identity, projective rank four, birationality and simple
disjoint zeros.

Saturate away basepoints and multiple covers. Cover the charts lost when choosing a nonzero
minor. Use exact linear algebra, a resultant, or a characteristic-zero ideal certificate.
Supply a small verification script. A modular rank bound needs a justified lift to the stated
characteristic-zero claim.

For a surviving parametrization give its implicit degree, arithmetic and geometric genera,
singularity multiplicities and verification of the septic. For an exclusion name every covered
stratum. Return two verdicts, one per genus, with the residual ideal or divisor class in any
open case.

## Return contract

Pure-Mathematical Filter Rule. Reject a route only by a contradiction, counterexample
or proved obstruction with stated hypotheses. A timeout or missing library leaves it OPEN.
DO NOT write uncompiled Lean. Give mathematical proofs and executable Python/SymPy only.
Use PROVED / COMPUTED / REFUTED / OPEN for each conclusion. State hypotheses for PROVED,
the exact domain and replay for COMPUTED, a witness for REFUTED, and the first gap for OPEN.
Label unexecuted code as such. Include the input, checks and exact output of executed work.
