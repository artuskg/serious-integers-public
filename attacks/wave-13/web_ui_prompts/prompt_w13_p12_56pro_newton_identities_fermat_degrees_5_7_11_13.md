# W13-P12 · Which Fermat degrees admit the symmetric Newton construction?

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

The arithmetic reference `FourTermEquation.lean:22-35` covers exponents $N\ge7$, $N\ne8$, general nonzero coefficients and off-line rational points over number fields. The exponent-five experiment below lies outside that target and tests the geometry.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Work over characteristic zero on $X_p:\sum_{i=0}^3 X_i^p=0$ for $p=5,7,11,13$. Let $e_j$ be the elementary symmetric functions. At $p=7$ the complete intersections $(e_2-se_1^2,e_3-(2s-1)e_1^3)$ for $7s^3-7s^2+1=0$ give the three seed sextics. The independent geometric census on $X_7$ gives 147 lines, no integral degree-two, -three or -five curves, 343 plane quartics, and 147 plane-sextic classes plus 1,029 smooth space sextics. Determine whether the mechanism or a rigorously specified generalization survives a change of exponent.

Start in the larger two-parameter family $e_2=a e_1^2,\ e_3=b e_1^3$ with $e_4$ free. On $e_1=1$, require the entire Newton power sum $P_p(1,a,b,q)$ to vanish identically in $q=e_4$. Compute its coefficient ideal over $\mathbb Q[a,b]$ at each exponent and give elimination/Gröbner certificates or an explicit parametrization. Check the projective closure at $e_1=0$, the irrelevant ideal and component dimensions. Distinguish “the complete intersection is contained”, “one component is contained” and “only isolated points are found”. A unit ideal on this chart excludes just this ansatz there.

For $p=5$ study degree-three plane or space cubics, plane/space quartics and quintics separately. Distinguish plane sections, residuals to coplanar lines and nonplanar curves. For $p=11,13$ test a second symmetric choice (for example a relation involving $e_4$ or a distinguished plane section) and certify smoothness or factorization of at least one candidate if possible. Use adjunction with $K_{X_p}=(p-4)H$, the correct Castelnuovo bound, diagonal automorphisms and the existence of lines to delimit the scope of any rigidity claim. The finite search for one Hilbert polynomial is evidence for that family only.

For the novelty comparison, locate actual primary theorems including those on Fermat Picard groups (Degtyarev, and Schütt–Shioda–van Luijk). Record what the theorem says about integral generation, degree range, characteristic, and whether it classifies effective irreducible curves. Compare with explicit constructions of low-degree curves, including independently known examples if available. Give author, title, year, theorem/page and verifiable identifier for each literature claim. Label an unchecked or unlocated prior census OPEN. Establishing absence of an earlier result requires more than a citation to line generation.

## Python 3.12 + SymPy starter

```python
from sympy import symbols, expand, Poly, factor

a,b,q = symbols("a b q")
P = [4,1,1-2*a,1-3*a+3*b]
# From n=4 the quartic characteristic recurrence includes P_0=4.
for n in range(4,14):
    P.append(expand(P[n-1]-a*P[n-2]+b*P[n-3]-q*P[n-4]))
assert Poly(P[5],q).coeff_monomial(q) == -5
assert expand(P[7].subs(b,2*a-1)) == 7*a**3-7*a**2+1
for n in (5,7,11,13):
    f = Poly(P[n],q)
    print(n, f.degree(), [factor(c) for c in f.all_coeffs()[:-1]])
print("fifth-power residual at a=b=0", P[5].subs({a:0,b:0}))
```

## Return

Return a four-row table of exact coefficient ideals, surviving curves/components and geometry, then distinguish the proved low-degree classifications, new restricted constructions and bibliography-backed novelty judgments.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
