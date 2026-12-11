# W15-P09 · Execute the two split-prime contact search for rational space septics

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Take q=29 or 71. Let X₇ be the surface W⁷+X⁷+Y⁷+Z⁷=0, let B be the plane curve X⁷+Y⁷+Z⁷=0, and write H_B for its line class. A nonplanar integral rational septic in characteristic zero must, by the audited specialization and degree-≤6 classification, give a nonplanar rational septic over both prime fields. In the birational plane projection its plane septic D cuts B in 7E, deg E=7, [E−H_B]∈J(B)[7]. The line-projection alternative cannot supply a nonplanar image. For a contact E the forms are F_E+λB, λ∈𝔽_q, where F_E restricts to the section cutting out 7E. There are 14,410,111,488 and 3,790,825,025,074 effective degree-seven divisors before contact. The zero class comprises respectively 871 and 5,113 line cuts, all with planar lifts. At either prime all 21 rational places of B are coordinate hyperflexes. FourTermEquation.lean:22-35 gives the ambient exponent and noncancelling Diophantine predicate. Use the contact method below to classify the curves.

Start beyond the zero class. For distinct hyperflexes P and Q, E=6P+Q has [E−H_B]=[Q−P]≠0 since B has genus 15. Use F_E=L_P⁶ L_Q for the tangent lines. The starter filters every member of one such pencil at both primes by counting its smooth rational points. Extend this through all ordered-pair orbits and all multiplicity partitions among the binom(27,7)=888030 degree-seven multisets supported on the 21 rational flexes. Tangent products construct every required section in this stratum. Determine the orbits under (μ₇²)⋊S₃ of order 294, preserving Frobenius. Include stabilizers on the lifts and their action on λ. Give orbit mass identities, canonical representatives and excluded/surviving counts at each test.

For the full search, generate closed-place partitions of degree seven (all 15 integer partitions), including single places of degree seven, with Frobenius-equivariant jets on B. Enumerate by orbit or a proved equivalent quotient, test h⁰(B,7H_B−7E)>0 and construct the section. A nonzero degree-zero divisor class with no section rejects E. Record checks against the solved zero class. For each nonbranch member test geometric integrality, branchwise contact on the normalization, and δ_total=15 for a rational plane septic. On a rational normalization check the remaining scalar seventh-power class over the prime field, reconstruct four basepoint-free binary septics, and verify the Fermat identity, span rank four, birational degree and nonsplit subsums. Match the 147-line intersection vectors and arithmetic genus across the primes. The normalization has exactly q+1 rational points. Singular image points have a different counting law.

For a full exclusion give independently replayable loop bounds and orbit counts, or a proof that a branch eliminates all its completions. For partial progress finish at least one specified nonzero-class orbit at each prime and give the surviving forms or the last rejection invariant. A survivor of a point-count filter, a split rational curve over one field, and a characteristic-zero lift have different evidentiary value.

## Python 3.12 + SymPy starter

```python
from collections import Counter
import sympy as s
assert s.binomial(27,7) == 888030
for q in (29,71):
    counts = [0]*q
    points = [(1,y,z) for y in range(q) for z in range(q)]
    points += [(0,1,z) for z in range(q)] + [(0,0,1)]
    for x,y,z in points:
        a,b = (x+y)%q,(x+z)%q
        B = (x**7+y**7+z**7)%q
        F = a**6*b % q
        if B:
            slots = [(-F*pow(B,-1,q))%q]
        else:
            slots = range(q) if F==0 else ()
        for lam in slots:
            grad = (6*a**5*b+a**6+7*lam*x**6,6*a**5*b+7*lam*y**6,a**6+7*lam*z**6)
            counts[lam] += int(any(k%q for k in grad))
    rejected = [k for k,c in enumerate(counts) if c>q+1]
    assert len(rejected) == {29:16,71:34}[q]
    print(q, "smooth point histogram", sorted(Counter(counts).items()), "excluded lambda", rejected)
```

Return runnable search code, precise field and coordinate conventions, orbit mass, intermediate counts and at least one reusable certificate per prime. A resource estimate alone leaves the execution question open.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
