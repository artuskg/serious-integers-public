# W13-P05 · Can descent or capacity retain a signed evaluation below quadratic jet cost?

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

Use `ArtinHolomorphy.lean:27-40` for the inertia-invariant determinant and `SharpMordellConjecture.lean:638-651` for the marked height comparison. `ExtendedRiemannHypothesis.lean:8-12` states the analytic endpoint. The local lifting axiom below is a proposed method, not an archive hypothesis.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Start beyond the power-indexed construction scored $(2,1,2)$ in the order Diophantine, analytic, geometric. Its arithmetic base carries a marked cotangent line, a polynomial coordinate $T$, and Frobenius tags $b_v(n)$ with $b_w(n)=b_v(fn)$ for residue degree $f$. Modifications at 5 and 7 commute. For an oriented five-cycle use $\epsilon(5A)=1,\epsilon(5B)=-1$, zero on other classes. Squaring interchanges the two signs, the fifth power kills both. This object already realizes a two-leg test. Its analytic obstacle is the cost of uniform vanishing.

Let $R$ be a complete mixed-characteristic DVR with uniformizer $\pi$ and finite residue field. For $d$ distinct residues lifted to $b_i$ put $D(T)=\prod(T-b_i)$. Requiring $P(b_i+\pi u)\in\pi^mR'$ for **every** $u$ over every finite unramified $R'/R$ gives $(\pi,D)^m$. The Hasse-jet quotient has length $d\binom{m+1}{2}$. On $r=dh+j$ saturated independent output directions, $0\le j<d$, the least possible cost is $d\binom{h+1}{2}+j(h+1)$. The signed difference of all $m$ jets at $\pm1$ alone costs $\binom{m+1}{2}$. A section supported at one specified horizontal lift can be cheap. State the replacement quantifier that lets it detect the required arithmetic datum.

Construct and compare (i) an unordered or symmetric evaluation, e.g. via a norm, alternating line, Weil restriction or determinant of a finite flat algebra, and (ii) a capacity-based evaluation on a specified non-archimedean analytic domain, possibly a Berkovich point. Give the integral source lattice, codomain, surviving independent rank, base change, a linear or precisely defined nonlinear notion of cost, and the invariant used in the estimate. Test $p=5,7$, quadratic unramified base change swapping signs and degree five destroying them. Show the two distinct modifications commute **on the same section**, including its archimedean norm and the ramification scaling of lengths. A symmetric polynomial may erase orientation. A norm congruence may define a non-additive set. Test both explicitly.

Seek $O(m)$ or $o(m^2)$ net colength while retaining a specified nontrivial signed statistic over a positive fraction of the old precision or a demonstrably sufficient substitute. Quantify information lost, denominator/covolume, number of independent conditions and nonzero auxiliary sections. At $m=\lceil\sqrt X\rceil$ insert the actual saving into a determinant or zero estimate. If no such construction works, prove a lower bound under named weakened hypotheses, and give a precise candidate still outside that theorem.

## Python 3.12 + SymPy starter

```python
from sympy import Matrix, binomial

m = 4
rows = [[int(binomial(n,j))*b**(n-j) if n >= j else 0
         for n in range(2*m)] for b in (-1,1) for j in range(m)]
hermite = Matrix(rows)
assert abs(hermite.det()) == 2**(m*m)   # invertible at both chosen primes
for p in (5,7):
    jcost = sum(m-j for j in range(m))
    v, w = (1,p**m), (p**m,1)
    assert all(x*y % p**m == 0 for x,y in (v,w))
    assert (v[0]+w[0])*(v[1]+w[1]) % p != 0
    print(p, "full length", 2*jcost, "signed length", jcost)
signs = (1,-1)
assert sum(signs) == sum(signs[::-1]) and signs[0]-signs[1] == -(signs[1]-signs[0])
```

## Return

Return either a worked subquadratic mechanism with its carried statistic and two-prime calculation, or a theorem ruling out an explicitly enlarged class. Score the three tests on the same object and state the estimate that would change the score.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
