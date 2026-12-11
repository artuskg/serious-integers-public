# W15-P10 · Classify degree-seven images from normalization genera one, two and three on X₇

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Over an algebraically closed field of characteristic zero, classify geometrically integral curves C of degree 7 on the Fermat surface Σ xᵢ⁷=0 in ℙ³, with normalization genus g=1,2,3. Include the g=0 boundary in the final table. Distinguish smoothness of the curve from singularity of a plane projection. H²=7, K=3H and the 147 lines generate the geometric Néron–Severi lattice integrally, of rank 91. For a nonplanar image, p_a≤6, C²=2p_a−23 and −(C−H)²=30−2p_a. A plane integral septic is an entire hyperplane section of arithmetic genus 15. Degree ≤6 controls are 147 lines, no integral degrees 2,3,5, smooth plane quartics, plane-sextic pencils and precisely 1,029 smooth genus-four space sextics. The ambient arithmetic condition is FourTermEquation.lean:22-35.

Use the normalization and its conductor to decide which *effective integral curves* realize the numerical classes. Let ν:T→C, L=ν*O_C(1), V⊂H⁰(T,L) the coordinate series. For a space image dim V=4 and deg L=7. Derive the correct h⁰ for each g, including any special cases. Explain the projection center in the complete embedding, all point-identifications and infinitely near conditions that can realize δ=p_a−g. For g=0 include rational parametrizations and the finite branch-contact criterion over the split primes. Use a degree-seven elliptic normal curve at g=1 and the hyperelliptic map at g=2. At g=3 treat the plane-quartic and hyperelliptic loci separately. Translate Σ sᵢ⁷=0 in H⁰(T,L⁷) into a rank condition or equations on each linear-series locus. Prove that any quotient by changes of sections keeps the Fermat coefficients or track the corresponding parameter change.

Recover conductor and adjunction on C and on the normalization. For a plane H compute singular points from the Fermat Gauss map [xᵢ]↦[xᵢ⁶], the tangent cone and the local δ values, including zero coordinates and multiple tangencies. A plane model of geometric genus g needs total δ=15−g. For space images test containing quadrics (smooth bidegrees, cone, reducible or nonreduced) and cubics (residual degree 14 on X₇, with components and multiplicities). Relate residual Hilbert polynomials to the conductor conditions already imposed. If no quadric or cubic is forced, bound that stratum without adjoining such a surface as a premise.

For independently reproducible intersection tests, index the Fermat lines by pairings ij|kl and exponents a,b mod 7 via xᵢ=−ζᵃxⱼ, xₖ=−ζᵇxₗ. Each line has self-intersection −5. Two distinct lines meet iff their four linear equations have rank ≤3. The hyperplane class is the sum of seven lines in any splitting hyperplane. Use D·L≥0 for an integral septic and the residuals to test the shell for each arithmetic genus. A shell enumeration alone was asked for previously. The new certificate must give an adjoint/conductor, linear-series or residual obstruction on a purported representative, or a normalized curve with its actual image and class.

## Python 3.12 + SymPy starter

```python
import sympy as s
rows = []
for g in range(4):
    rank = int(s.Integer(7)+1-g)
    for pa in range(g,7):
        rows.append((g,rank,pa,pa-g,30-2*pa))
    assert rank-1 == 7-g and all(pa-g>=0 for pa in range(g,7))
    print("g, h0(L), plane delta",g,rank,15-g)
for a in (1,2,3):
    b=7-a
    pa=(a-1)*(b-1)
    print("smooth quadric class", (a,b), "arithmetic genus", pa,
          "normalization delta", [(g,pa-g) for g in range(4) if g<=pa])
assert {(r[2],r[4]) for r in rows} == {(i,30-2*i) for i in range(7)}
```

Return a table indexed by plane/space, g, p_a and singularity, with existence, exclusion or first unresolved incidence scheme. Give equations and normalization for an existence claim, and an exhaustion argument for a classification claim.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
