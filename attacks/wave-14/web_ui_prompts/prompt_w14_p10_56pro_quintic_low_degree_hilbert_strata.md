# W14-P10 · Complete the missing Hilbert strata in the degree-five Fermat surface census

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Over $\overline{\mathbb Q}$ compare $X_m:\sum_{i=0}^3x_i^m=0$ for $m=5,7$. The quintic surface has **75** standard lines ($3\cdot5^2$), not 50. The number 50 concerns elliptic quintics invariant under a specified free cyclic action, a different object. Its line lattice has rank 37; for the septic it has rank 91 and index one. Fix a primitive $m$th root of unity and generate each line from a pairing and two scalars $-\zeta^a,-\zeta^b$. Use integral generation in characteristic zero (Degtyarev; Schütt–Shioda–van Luijk) with the required hypotheses. `FourTermEquation.lean:22-35` concerns the separate arithmetic height statement. Its exponent range begins at 7.

Take the following earlier search results as comparison data to be checked if used in a proof: 125 smooth quintic-surface conics; zero line-nef classes for integral plane or twisted cubics; 75 moving plane-quartic pencils; 2,250 candidate integral space-quartic classes of $p_a=1$ whose geometric genera were unresolved. Fifty group-invariant elliptic quintics are explicit (Böhning–Graf von Bothmer–Sosna, Proposition 4.12 of arXiv:1206.1830). The rank calculation or this invariant subset alone cannot exhaust all quintics. The two-parameter homogeneous Newton ansatz $e_2=a e_1^2,\ e_3=b e_1^3$ gives a nontrivial coefficient ideal only at 7 among 5,7,11,13 on $e_1=1$. This constrains that ansatz alone.

1. Prioritize the unresolved space quartics with $p_a=0$ and $1$ on $X_5$. Classify the $p_a=1$ classes by actual smooth, nodal or cuspidal normalization; give equations up to symmetry and certify their Jacobian ideals. For $p_a=0$ complete the degree-four, square $-6$ shell. Then enumerate **all** nonplanar degree-five shells ($p_a=0,1,2$; square $-7,-5,-3$), including classes without cyclic symmetry. Test which are reducible, nonreduced or have a unique integral representative. Give orbit sizes and stabilizers, a completeness certificate for the lattice search and an effectivity/normalization certificate for each claimed family. A Riemann–Roch inequality alone does not establish integrality.
2. Assemble $d=1,\ldots,5$ for the quintic, with planar and nonplanar columns and genus/Hilbert polynomial. A plane quintic is a hyperplane section; describe the appropriate open locus in the dual projective space and special integral singular strata, counting classes separately from members. On a plane through a line test the residual quartic. Use the identity on $e_1=0$ to explain why residual conics arise at 5 and quartics at 7. Compare any cubic claim with nonnegative intersections against **all** lines.
3. Explain which numerical sieve and geometric steps break when the quintic class is transplanted to the septic. The complete septic census has no $d=2,3,5$, 343 smooth plane quartics, 147 plane-sextic pencil classes and 1,029 smooth space sextics of genus four. Relate the last number to three Newton seeds and $7^3$ diagonal translations, without extending their classification to other exponents. If the full quintic census remains open, identify a specific unresolved orbit or shell and supply the strongest newly exhausted one.

## Python 3.12 + SymPy starter

```python
from itertools import combinations
from sympy import expand, factor, symbols
x,y,z = symbols("x y z")
v = (x,y,z,-x-y-z)
def elementary(k):
    from math import prod
    return sum(prod(a) for a in combinations(v,k))
e2,e3,e4 = map(elementary,(2,3,4))
assert expand(sum(a**5 for a in v)+5*e2*e3) == 0
assert expand(sum(a**7 for a in v)-7*e3*(e2**2-e4)) == 0
for m in (5,7):
    print("standard lines",m,3*m*m)
print("quintic conic on the symmetric plane",factor(e2),"septic residual",factor(e2**2-e4))
```

Return the two degree tables, the orbit data, equations of new representatives, and independently replayable coverage checks. Credit a new result only for a stratum beyond the supplied controls.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
