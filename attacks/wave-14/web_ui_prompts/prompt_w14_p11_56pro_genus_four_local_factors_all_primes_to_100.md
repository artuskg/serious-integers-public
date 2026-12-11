# W14-P11 · A complete prime-ideal table through 100 for three genus-four moduli points

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Set $K=\mathbb Q(\zeta_7)^+$, $7s^3-7s^2+1=0$ and $C_s=(e_2-se_1^2=e_3-(2s-1)e_1^3=0)\subset\mathbb P^3_K$, where $e_i$ are elementary symmetric functions. The three seeds yield $3\cdot343=1029$ embedded sextics on $X_7$ after diagonal translations. The original height statement (`FourTermEquation.lean:22-35`) mentions none of their Euler factors. All prime numbers $p\le100$ are in scope, including primes not congruent to 1 modulo 7.

1. Give an exact moduli descriptor for each seed. The canonical model is a $(2,3)$ complete intersection; in characteristic zero its quadric matrix has determinant $(8s-3)/16$. Classify its rank and rulings over $K$. With $A_s=(3-8s)/4$, $B_s=3(7-12s)/8$ test whether $B_s^2/A_s^3$ really separates the three abstract curves; give the equivalence relation used, an exact minimal polynomial and isolating intervals. Distinguish a coordinate invariant under permutations from an invariant under the full projective stabilizer. Use this descriptor to label the local-factor records.
2. Enumerate every prime ideal over every $p\le100$ once for a fixed $K$-model and specify the permutation of rows for the other embeddings. For $p\ne7$ the residue degree is the order of $p$ in $(\mathbb Z/7)^\times/\{\pm1\}$. Classes $\pm1$ split, all other classes are inert of degree three. For an inert prime the natural curve is over $\mathbb F_{p^3}$; a claim about $\#C_s(\mathbb F_p)$ needs a separately exhibited descent. Use $t=1/s$ integral with $t^3-7t+7=0$ at 7. Identify bad prime ideals and distinguish a singular displayed equation from bad reduction of the curve. Check the reported candidates above $2,7$ and just one prime above 13. At a bad ideal report the chosen special-fibre count when defined and the inertia-invariant local factor if obtainable; omit a smooth genus-four polynomial there unless justified.
3. At good residue fields $\mathbb F_q$ give $\#C_s(\mathbb F_q)$ and the **full** degree-eight polynomial $\det(1-T\operatorname{Frob}_q\mid H^1)$ with the convention trace $=q+1-\#C$. Here are concrete, falsifiable shortcuts. One proposed elliptic quotient is $E_A:w^2=\mathrm{disc}_z(z^4-z^3+sz^2-(2s-1)z+u)$. A second is the smooth completion of $E_T:Y^2=(1-X)[1+3X-4s(X+1)^2+4(2s-1)(X+1)^3]$. Verify the quotient maps and the $S_4$ idempotent argument for $\operatorname{Jac}(C_s)\sim E_A\times E_T^3$ over the specified field, including exceptional characteristics for the displayed quotient models. A candidate at $p=29,\ s=7$ is $(1+9T+29T^2)(1+5T+29T^2)^3$. Earlier split-prime examples at 29,41,43 are controls. The new deliverable is the complete prime-ideal table, especially the inert rows, an independent count and the moduli fingerprint.
4. Check the polynomial independently by point counts over $\mathbb F_{q^j}$ for $1\le j\le4$ on one feasible good prime (Newton identities plus duality), and at least one direct or cohomological check at an inert prime. Supply finite-field defining polynomials, embeddings, treatment of missing affine points and reproducible source. Use the factorization to decide where an elliptic/genus-two grouping has geometric meaning and which global $L$-function assertions remain undetermined.

## Python 3.12 + SymPy starter

```python
from sympy import Matrix, factor, legendre_symbol, symbols
s = symbols("s")
Q = Matrix(4,4,lambda i,j: -s if i==j else (1-2*s)/2)
assert factor(Q.det()-(8*s-3)/16) == 0
# e1=1: after choosing x,y, z+w=h and zw=k are forced by e2.
p = 71
squares = {i*i%p for i in range(1,p)}
def pairs(D):
    D %= p
    return 1 if D == 0 else (2 if D in squares else 0)
roots = [r for r in range(p) if (7*r**3-7*r*r+1)%p == 0]
assert roots == [7,28,37]
for r in roots:
    count = 6 if legendre_symbol(-1,p) == 1 else 0  # e1=0 at odd p
    for x in range(p):
        for y in range(p):
            h = (1-x-y)%p
            k = (r-x*y-(x+y)*h)%p
            if (x*y*h+(x+y)*k-2*r+1)%p == 0:
                count += pairs(h*h-4*k)
    assert count == {7:72,28:120,37:72}[r]
    print("F71 seed, projective count, trace",r,count,p+1-count)
```

Return one machine-readable row per prime ideal, a completeness count by residue degree, exact equations/invariants, and separate flags for bad fibres, justified local factors and conditional factorizations.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
