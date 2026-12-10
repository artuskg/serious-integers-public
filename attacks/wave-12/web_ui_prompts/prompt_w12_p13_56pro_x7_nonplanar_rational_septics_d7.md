# W12-P13 · Test nonplanar rational septics on the Fermat septic

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Let X₇⊂ℙ³ be ΣX_i⁷=0 and let C be an integral nonplanar degree-seven curve with rational
normalization. Find an exclusion, an explicit example, or a sharply reduced finite problem.
Use the supplementary degree≤6 theorem at `f3ca3093023bdca977f7f3d184bda1ae9961954e`
in addition to the original pin. Keep this probe on geometric genus zero and degrees of maps.
Use p=29 and 71. The equality between the curve degree and the covering degree changes the sieve.

## Descent and reduction before enumeration

`FourTermEquation.lean:22–27` gives the related number-field inequality including its off-line
condition. A degree-seven calculation concerns only a geometric obstruction attached to it.
The nonplanar genus bound is p_a≤6. Adjunction gives C²=2p_a−23≤−11.
Show that the 147 liftable lines spanning NS⊗ℚ in characteristic zero (rank 91) and negativity
descend the image to ℚ(ζ₇). At either split prime, construct its Cartier specialization.
Use stable maps for the normalization and record the special cycle with multiplicities.
Exclude an all-lines cycle by intersecting with the same lines in characteristic zero.
For degrees <6 use the rational-image exclusions of `attacks/wave-10/carbon_audit_astra_w10_x7_m72.md:67–74`.
At 29 a nonlinear sextic plus a line would have a unique degree-six geometric component:
prove that it descends to the prime field, then apply the genus obstruction there.
The mod-29 proof is at `attacks/wave-11/astra_w11_x7_pa4_and_p29_sieve.md:3–11`.
At both primes the newer `attacks/wave-11/fable_w11_x7_nodal_sextics.md:153–165` classifies
space sextics over the algebraic closure. At 71 use it to exclude the nonplanar component.
For any remaining planar residual supply a characteristic-71 normalization argument
or identify the surviving case. Distinguish the characteristic-zero plane pencil result.
Test every other mixed or multiple degree partition and account for inseparable maps.
If a rational integral septic remains, descend its normalization and exhibit the prime-field
degree-seven homogeneous parametrization. Retain the distinction between a curve and a line cover.

## Projection at the boundary d=7

Project away from one coordinate point. Resolve the alternatives (deg map, deg image)=(7,1)
or (1,7). The preimage of a line is in a plane; handle it and the branch plane explicitly.
In the birational case restrict the seven deck translates to the plane branch septic B.
For a split lift derive D|_B=7E, deg E=7 and [E−H_B]∈Jac(B)[7].
Prove any converse you use: seventh contact need not trivialize the cyclic cover of D.
The restriction of septic plane forms now has a kernel spanned by the equation of B.
Before restriction there are 36 coefficients. Determine the pencil above each contact class,
remove the branch equation itself, and count possible prime-field lifts up to scalars.
In degree six, an axis contact forced a linear factor to vanish identically (order ≥7>6).
At d=7 equality is possible. Include cusp-supported divisors, with multiplicities and
all Frobenius partitions. The 21 cusps over 𝔽₂₉ cannot be discarded.
Degree-seven places can lie over lower-degree coordinates. Recheck projection labels and
trace weights before reusing any quotient-Jacobian test from the sextic sieve.
Use divided powers/series lifting when a length-7m jet reaches characteristic 29.
A matrix with ordinary division by every jet index is invalid in that range.

## Quantify the search

Use the closed-place counts in `attacks/wave-11/astra_w11_x7_pa4_and_p29_sieve.md:44–54`
through degree six. The following control predicts the seventh count by the same character sums.
Its last result counts *all* effective degree-seven divisors before contact and quotient tests.

```python
from math import comb
q = 29
log7 = {pow(2,k,q):k%7 for k in range(q-1)}
def mul(a,b):
    return [sum(a[j]*b[(i-j)%7] for j in range(7)) for i in range(7)]
tr = [0]*7
for a in range(1,7):
    for b in range(1,7):
        if (a+b)%7 == 0:
            continue
        alpha = [0]*7
        for x in range(2,q):
            alpha[(a*log7[x]+b*log7[(1-x)%q])%7] -= 1
        v = [1]+[0]*6
        for _ in range(7):
            v = mul(v,alpha)
        tr = [s+t for s,t in zip(tr,v)]
assert len(set(tr[1:])) == 1
closed = [21,490,8330,171402,4094832,99140181,(q**7+1-tr[0]+tr[1]-21)//7]
assert closed[-1] == 2464359933
A = [1]+[0]*7
for d,c in enumerate(closed,1):
    A = [sum(A[n-j*d]*comb(c+j-1,j) for j in range(n//d+1)) for n in range(8)]
assert A[7] == 14410111488
```

Explain the sign of each Jacobi sum and the subtraction of degree-one places. Cross-check
N₇ by an independent zeta-polynomial or orbit computation. Price label tables, matrix sizes,
pencil sizes and memory. Execute a bounded exact stratum with an independently checkable count.
An empty sample is not a comprehensive sieve. If feasible, cover every orbit with its weight.

## Wronskians, differential identities and terminal tests

For four degree-seven binary forms test common zeros, span, immersion and cancellation.
Recompute the Wronskian and any third-order ODE at d=7. With simple disjoint roots the
expected forced degree is 140 against the degree ceiling 141; prove the hypotheses or classify
exceptions. At 71 one has 49<71; at 29 test dependence over the 29th-power subfield.
Compare with `attacks/wave-11/astra_w11_x7_pa4_and_p29_sieve.md:94–106`.
For each surviving projection test absolute integrality, seventh-root splitting and normalized
genus. Over 𝔽₂₉ an integral rational curve has 30 points on its normalization.
Return prime-by-prime results, the exact coverage denominator and a characteristic-zero verdict.
A finite-field survivor needs a lifting proof before it yields a characteristic-zero construction.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
