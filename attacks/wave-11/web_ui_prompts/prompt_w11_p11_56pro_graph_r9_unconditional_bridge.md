# W11-P11 · The unconditional R9 bridge from uniform Lang to uniform curve counts

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin a1f8204efc9bc85090e2a433366e53f8a6cf302a.
TAR SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
Archive lines refer to statements_only.tar, extracted under statements_only/statements_only/.
Wiki v14 covers B01–B244. Gate-B audits #21 and #22 bring the module census to 72/72.
Wiki v14 evidence at wiki/pages/10-verified-building-blocks.md:521–523, 705–711 and 949–953.
The Wave 6 companion citations below refer to attacks/lean_direct/.

Give an archive-literal proof or a precise obstruction to UniformBombieriLang.Statement →
UniformMordellCount.Statement. Write a paper proof with a declaration-level handoff for Lean
4.34.1, entirely in mathematical prose. W4 records this mathematical implication. The
certified conditional chart theorem leaves a geometric gap.

The target here is that gap, including arbitrary extension-valued tuples, not a new graph
reduction.

## Exact interfaces

UniformMordellCount.lean:27–42 and UniformMordellCount.lean:50–63 define a smooth proper
geometrically integral relative curve C/F, forms by intersection over all stalks in its
function field, genus g by finrank of those forms and Point as sections of C→Spec F. For
d=[F:ℚ] and g≥2 the target is ENat.card C.Point ≤degreeBound(g+d). See
UniformMordellCount.lean:70–73.

UniformMordellCount.lean:12–19 sets `degreeBound=J^[16](b↦ack(4b+21,b+5))`, where J(G)(b)
iterates G on b exactly `G^[99](b)` times. UniformBombieriLang.lean:66–74 gives bounded-degree
affine set cutouts and coordinate-field points. UniformBombieriLang.lean:86–100 gives
Uniformly and Count over algebraically closed k of characteristic 0.

Its rank bound is over adjoin ℚ t for algebraically independent t. Take k=ℚ̄, t=∅, K the image
of F. For every extension field L/k and tuple ξ annihilating every polynomial vanishing on X,
Count requires GeneralType k (adjoin k (range ξ)). Its bound on (points K X).encard is
ack(23,σ+1).

UniformBombieriLang.lean:42–48 defines Regular and GeneralType using all valuation DVRs
containing k, a normalized derivation matrix, m>0, a nonzero coefficient and regular products
with each basis element.

## Discharge the source-to-geometry obligations

Show the archived forms space equals global regular differentials and commutes with the chosen
base change. Under exactly the target hypotheses prove the tricanonical system embeds over F
with degree 6g−6 and h⁰(3K)=5g−5. Use an F-basis, including for hyperelliptic genus two.

In ℙ^(5g−6) take all q=5g−5 standard affine charts. Give the exact polynomial set for each Xᵢ
over k. Prove set-theoretic generation in degree ≤2, e.g. using the ideal-generation theorem
for line bundles of degree ≥2g+2. Verify the threshold and field hypotheses, especially
equality at g=2.

If instead using projection cutouts of degree 6g−6, reprice the whole chart cover and its
count. Choose the first nonzero homogeneous coordinate of each F-point and dehomogenize there.
Map scheme-theoretic sections into the tagged union in K-coordinates, then prove injectivity.

Handle overlapping charts and independence of representative. Do not assume each chart gets a
fresh budget.

## Check the all-prime condition

For any L and ξ with I(Xᵢ)⊂ker(eval_ξ), identify the induced prime of the affine coordinate
domain. Show that the adjoined field is isomorphic over k to the fraction field of the
quotient by this prime. Show why the two possibilities are k at a closed point and the curve field at
the generic point.

Transport the full archive predicate along that isomorphism. Restriction to ℚ̄-valued tuples
loses the generic point. At k use n=0,m=1,g₀=1 and det of the empty matrix equal to 1. At k(C)
choose independent ω₀,ω₁, put z=ω₁/ω₀. Show z is a transcendence basis element and d/dz
extends across the finite separable field extension. Write ω₀=h dz and ω₁=zh dz.

For every DVR containing k, find a centre on the proper smooth curve and a parameter u there.
Exhibit a∈O with h=aD(u) and the analogous data for zh. Account for every possible centre,
including a putative generic one. Cite the exact lemma that identifies a dominating DVR with
the local ring.

Check finite generation separately. A lower bound on geometric genus alone does not construct
these data.

## Reuse the checked algebra

B113 and the Wave 6 chart work cover the algebraic part. In the companion module
Wave6_R9_AlgebraicCore_And_W5_Hardening.lean:51–98 supplies the base field and regular-pair
introductions. Wave6_R9_AlgebraicCore_And_W5_Hardening.lean:250–252 gives
ack(23,5b+1)≤degreeBound(b) for b≥2.

Wave6_R9_AlgebraicCore_And_W5_Hardening.lean:483–490 factors every specialization through a
unique tag. Wave6_R9_AlgebraicCore_And_W5_Hardening.lean:560–583 applies Count once to the
tagged union given quadrics, q≥2, M+1≤5b, q+1≤5b, field rank≤5b and the general-type
hypothesis on each chart.

For b=g+d check all inequalities, ambient dimension M and the exact ENat/encard comparison. A
separate route may sum chart counts only after proving its multiplier fits the target budget.

## Exact nonvacuity control

For y²=x⁵−1 use tricanonical coordinates [1,x,x²,x³,y] times (dx/y)³. Check the chart at
infinity and the locus where the first coordinate vanishes, in addition to this identity.

```python
import sympy as S
x,y = S.symbols("x y")
a,b,c,d,e = 1,x,x**2,x**3,y
rels = [b*b-a*c,b*c-a*d,c*c-b*d,e*e-c*d+a*a]
assert all(S.rem(r,y*y-x**5+1,y)==0 for r in rels)
for g in range(2,10):
    q,M = 5*g-5,5*g-6
    assert 6*g-6 >= 2*g+2 and max(q+1,M+1) <= 5*(g+1)
```

In the example test both the generic tuple and a closed evaluation against the same chart
ideal. Return a table mapping every binding hypothesis to its proof, existing verified
declaration, or exact open lemma. State version 4.34.1 identifiers only when verified.
Describe unavailable interfaces by their precise mathematical types.

Identify a counterexample only if it meets the literal premises. A missing library lemma is a
handoff obligation. Conclude separately on the mathematical implication and on what has
already been kernel-checked.

## Return contract

Pure-Mathematical Filter Rule. Reject a route only by a contradiction, counterexample
or proved obstruction with stated hypotheses. A timeout or missing library leaves it OPEN.
DO NOT write uncompiled Lean. Give mathematical proofs and executable Python/SymPy only.
Use PROVED / COMPUTED / REFUTED / OPEN for each conclusion. State hypotheses for PROVED,
the exact domain and replay for COMPUTED, a witness for REFUTED, and the first gap for OPEN.
Label unexecuted code as such. Include the input, checks and exact output of executed work.
