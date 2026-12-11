# W15-P11 · Low-degree Hilbert strata on the Fermat nonic and undecic

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

In characteristic zero let X_N be the surface in ℙ³ defined by p_N=Σ xᵢᴺ=0, for N=9 and 11. Classify or exclude integral space curves of degree ≤8, beginning with all complete intersections of types (2,3) and (2,4). Treat (3,3) separately as a degree-nine comparison. Study the singular and smooth loci, the possible non-complete-intersection space curves and plane strata if claiming a census of all low degrees. The exponent condition in FourTermEquation.lean:22-35 includes 9 and 11 and excludes 8. Geometric containment is a different question.

On X₇ three seeds (e₂−s e₁², e₃−(2s−1)e₁³) for 7s³−7s²+1=0 generate 3·7³=1,029 smooth canonical sextics by diagonal translation. Earlier restricted Newton-ideal calculations used exponents 5,7,11,13 and the family e₂=a e₁², e₃=b e₁³. Its 11 result only treats those equations. Determine both the nonic coefficient ideal and what survives beyond the two-parameter family at each exponent. Include X₉'s power map [xᵢ]↦[xᵢ³] to the Fermat cubic, with actual pullback degrees and splitting of components. For X₁₁ seek a distinct obstruction or example. When restricting to e₁=1, audit components supported on e₁=0.

For general Q,C of degrees 2 and 3, solve p_N=Q A_{N−2}+C B_{N−3}. Use the analogous degrees for (2,4) and (3,3). Set up the incidence ideal, the quotient by generator changes and saturation to remove common components and singular or reducible complete intersections only in the smooth-integral subproblem. Track the group action on the incidence variety. The diagonal-permutation group preserves the fixed Fermat form, and arbitrary projective transformations can move the defining form. Classify smooth-quadric bidegrees, quadric cones and cubics without a quadric. Give a coefficient certificate for elimination or an explicit regular sequence, geometric integrality, dimension and smoothness/normalization of any survivor. A dimension count in a parameter space does not decide membership of the Fermat point.

Use Hilbert polynomials and K_X=(N−4)H to constrain C². Check independent good reductions with separability and lifting hypotheses for conclusions in characteristic zero. Report all degrees left outside the tested strata and how a claimed global exclusion would reach them.

## Python 3.12 + SymPy starter

```python
import sympy as s
a,b,z,t=s.symbols("a b z t")
P=[4,1,1-2*a,1-3*a+3*b]
for n in range(4,12):
    P.append(s.expand(P[-1]-a*P[-2]+b*P[-3]-z*P[-4]))
for n in (7,9,11):
    eqs=s.Poly(P[n],z).all_coeffs()
    basis=s.groebner(eqs,b,a,order="lex")
    if n in (9,11):
        assert list(basis) == [1]
    else:
        assert list(basis) == [b-2*a+1,7*a**3-7*a**2+1]
    print("exponent",n,"restricted coefficient ideal",list(basis))
assert s.expand(P[4]-(1-4*a+2*a*a+4*b-4*z))==0
for d,e in [(2,3),(2,4),(3,3)]:
    genus=1+d*e*(d+e-4)//2
    print("CI degrees",d,e,"Hilbert polynomial",d*e*t+1-genus)
```

Deliver an exponent-by-stratum table. Mark which results range over arbitrary defining forms. Include a reproducible regular-sequence or elimination certificate for the strongest genuinely new case.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
