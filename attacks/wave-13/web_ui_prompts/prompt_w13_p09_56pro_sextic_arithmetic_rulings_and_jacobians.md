# W13-P09 · Arithmetic of the 1,029 canonical space sextics on the Fermat septic

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

The ambient archive statement `FourTermEquation.lean:22-35` is a height inequality on four-term solutions with a no-cancellation condition. Use the independent geometric classification below.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

In characteristic zero let $X_7:\sum_{i=0}^3 x_i^7=0$. Write $e_i$ for the elementary symmetric functions. For each of the three roots of $7s^3-7s^2+1=0$ put $C_s:(e_2-se_1^2,e_3-(2s-1)e_1^3)=0$. The three seeds and their $7^3$ diagonal translates per seed give exactly the 1,029 smooth nonplanar integral sextics. Each is a complete intersection $(2,3)$ of genus 4. The parameter field is $K=\mathbb Q(\zeta_7)^+$. The coordinates for a diagonal translate can involve $\zeta_7$. Permuting coordinates acts on each seed. Determine intrinsic and arithmetic invariants, beyond the count.

1. Identify the canonical embedding and its unique quadric, the geometric gonality and the trigonal pencils. Compute the determinant square class controlling the two rulings over $K$, account for the possibility of a ruling over a nonsplit conic, and determine which degree-three maps are defined over $K$ and over smaller fields of moduli.
2. Determine $\operatorname{Aut}_{\bar K}(C_s)$ using the stabilizer in the **whole** projective automorphism group of the canonical quadric and of the cubic modulo the quadric. $S_4$ is visible. The order-24 stabilizer in the monomial automorphism group of $X_7$ gives only a subgroup of the intrinsic group. Decide whether the three conjugates are isomorphic as abstract curves. Give a separating invariant or explicit isomorphism, and distinguish minimal embedded field, field of moduli and effective descent of the abstract curve and of a marked translate.
3. Compute quotient genera/ramification for the coordinate permutations, the action on $H^0(K_C)$, and rational idempotent factors of $\operatorname{Jac}(C_s)$. Specify the ground field and the meaning of modularity (for example a factor of a given modular Jacobian). Produce quotient equations or isogeny correspondences. Use local $L$-polynomials at several prime ideals to test stronger CM, splitting or modular identifications.
4. Decide actual bad prime ideals over the candidate rational primes $2,3,5,7,13,181,883$ obtained from a crude Jacobian/resultant exclusion for the displayed seeds. Distinguish singular reduction of these equations from intrinsic and potentially good reduction. Give $K$-points or proved exclusions, discuss rational points only on a specified descent, and state a meaningful torsion question using $\operatorname{Jac}(C_s)(K)$ or the image of $P-P_0$ for a declared base point. Find a certified torsion subgroup or upper bound from good reductions.

## Python 3.12 + SymPy starter

```python
from itertools import combinations, product
from sympy import discriminant, symbols

s = symbols("s")
assert discriminant(7*s**3-7*s*s+1,s) == 49
p = 29
roots = [r for r in range(p) if (7*r**3-7*r*r+1)%p == 0]
counts = dict.fromkeys(roots,0)
for j in range(4):
    for tail in product(range(p), repeat=3-j):
        v = (0,)*j + (1,) + tail
        e1 = sum(v)
        e2 = sum(x*y for x,y in combinations(v,2))
        e3 = sum(x*y*z for x,y,z in combinations(v,3))
        for r in roots:
            if (e2-r*e1**2)%p == 0 and (e3-(2*r-1)*e1**3)%p == 0:
                assert sum(pow(x,7,p) for x in v)%p == 0
                counts[r] += 1
assert counts == {2:54, 7:54, 21:54}
print("residue, point count, trace on H1", [(r,n,p+1-n) for r,n in counts.items()])
```

## Return

Return an invariant table by seed and field, a proof or certificate for the full group and Jacobian claims, and explicit remaining alternatives where the arithmetic data do not yet determine them. Equal traces at the three degree-one primes above 29 alone cannot identify an isogeny.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
