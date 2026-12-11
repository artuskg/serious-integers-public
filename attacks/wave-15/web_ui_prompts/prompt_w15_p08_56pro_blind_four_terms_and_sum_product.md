Four powers, addition and multiplication

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Use just the following two signatures and one fixed ring map. Construct a mathematical object with specified morphisms, an invariant and a rule for composition. Derive a checkable mathematical consequence or give an explicit obstruction. Explain what your object forgets.

For any number field F and integer N≥7 other than 8, take four nonzero coefficients c_i and four coordinates x_i satisfying Σ c_i x_i^N=0. Assume every sum of two distinct terms is nonzero. Then N times the projective logarithmic height of x is at most the projective log height of the tuple of reciprocal coefficients plus two terms. The first is Ackermann(13,28) times the sum of log norms of the primes at which any coefficient has nonunit valuation. The second is Ackermann(13,[F:ℚ]+29) times 1+log of the absolute field discriminant. The height and prime sum here use the number field's unaveraged convention.

The other signature uses a number field of degree at most d. Take three finite nonempty sets A,B,C of size at most M, with zero excluded from A and C. For sufficiently large M either |A+B|>|A||B| M^(−1/(n+1)) or |AC|>|A||C| M^(−1/(n+1)). A threshold is nine iterations of x↦2^x starting at 10^9(n+1)^2+d. For a single nonempty finite set A and h≥2, the larger of the numbers of distinct h-fold sums and products, repetitions allowed, is at least |A|^(h−1/(n+1)) divided by nine iterations starting at 10^9 h^4(n+1)^2+d+1.

Keep the arrow R=ℤ[u]/(u²+4) → S=ℤ[v]/(v²+1) fixed, with u↦2v. At each of 2,3,5 compute both fibres with multiplicities, the map, Frobenius, kernel and cokernel, and compare the two integral trace forms. Track split components with a declared ordering. Give an equivalent change of presentation and one mathematically inequivalent modification that shares some observable with the original.

Commit to exactly two distinct forecasts of additional mathematical laws before any comparison. Choose their domains yourself. Each row must give a complete quantified prediction, an explicit numerical or algebraic specialization that could fail, an uncertainty, and a competing prediction allowed by the same visible information. State the precise implication, if any, from the signatures to each row.

Python 3.12 + SymPy starter

BEGIN PYTHON
from itertools import combinations, product
import sympy as s
x = s.symbols("x")
terms = [1,1,1,-3]
assert sum(terms)==0 and all(a+b for a,b in combinations(terms,2))
coeffs = [1,1,1,-s.Rational(3,128)]
assert sum(c*u**7 for c,u in zip(coeffs,[1,1,1,2])) == 0
A = {1,2,4}
for h in [2,3]:
    tuples = list(product(A, repeat=h))
    print("h, sum count, product count", h,len({sum(z) for z in tuples}),len({s.prod(z) for z in tuples}))
for p in (2,3,5):
    for d in (1,2):
        mod = s.Poly(x*x+d*d,x,modulus=p)
        gen = s.Poly(x,x,modulus=p)
        print("p, scale, images of 1 and generator under Frobenius",p,d,1,(gen**p % mod).as_expr())
END PYTHON

Return the two frozen rows, then the construction, fibre computations and falsification attempts. Keep assertions about the supplied inequalities distinct from predictions about unseen ones.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
