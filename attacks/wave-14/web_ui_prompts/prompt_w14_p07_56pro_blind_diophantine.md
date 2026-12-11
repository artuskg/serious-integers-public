Presentations for effective inequalities on integral points

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Use only the mathematical data in this message. Fix the absolute logarithmic height h. For coprime positive integers a,b with c=a+b one asks for c ≤ K(n) rad(abc)^(1+1/(n+1)), with K a threefold power-of-two tower at 12n+90. For a number field L of degree d and x different from 0,1, let R_L(x) be the sum of log residue norms at primes where x or x−1 has nonunit valuation, divided by d. A fixed-degree estimate bounds h(x) by (1+1/(n+1))(R_L(x)+log|disc L|/d)+C(d,n). An all-degrees version separates the coefficient of the radical from a term depending on the field.

For a real root α of an irreducible integer polynomial of degree e≥2, large log denominator relative to an explicit function of e,n times 1+log(sum of coefficient magnitudes) gives |α−a/b|>b^(−2−1/(n+1)). For r≥2 choose independent r-tuples from a finite list of linear forms at each infinite place and each selected finite place. A small product of normalized evaluations and a height above a threshold in the list height, field discriminant and selected prime costs forces a nonzero linear relation for the point. If H_L is the list height, its normal has height at most 4^r(r+1)^2(1+H_L).

For a smooth homogeneous G of degree m≥4 over L and G(P)=0, P_i≠0, let H_G be the sum of the absolute log heights of its coefficients. Each h(P_j/P_i) is at most (15md)^(2·10^8 d)(1+H_G+log|disc L|)+(15md)^(4·10^15 d). For squarefree y^N=f(x) with N≥2, 3≤a(N−1) and deg f=aN or aN−1, the corresponding bound on h(x) uses 15(deg f+1)d as both bases and the coefficient height sum for f. For a general irreducible affine plane equation, one uses the dimensions of spaces of functions with prescribed pole bounds on its function field to recognize genus, and for integral points counts the places where either coordinate has a pole.

Construct a typed arithmetic object that can evaluate at least two of these assertions. Specify inputs, morphisms, the rule for composing them, an invariant of the presentation, and the inequality or test exported by the object. Work one primitive integer triple and one permitted smooth curve through it. Compare two changes of affine coordinates, including the induced change in the input heights. Exhibit a proposed invariant that fails, or competing constructions with identical visible outputs and different extrapolations.

Freeze R=ℤ[2i] ⊂ S=ℤ[i] with i²=−1. At p=2,3,5 compute both fibre rings, the map, its image, kernel and cokernel over the prime field, the p-th power map on each side and its compatibility with the inclusion. Carry the invariant you constructed through all three cases. Include a failed simplification of the data with a concrete witness.

Before receiving any further information, record three independently checkable predictions for further statements your construction would suggest. Choose the phenomena yourself. For each give the mathematical inputs, quantifier order, formula or interval, a small specialization and a test that would distinguish a rival formula. State whether it is forced, conjectural or underdetermined; in the last case give two explicit extensions agreeing on the supplied examples.

Python 3.12 + SymPy starter

BEGIN PYTHON
from itertools import product
from sympy import Matrix
def mul(v,w,d,p):
    a,b = v
    c,e = w
    return ((a*c-d*b*e)%p,(a*e+b*c)%p)
def frob(v,d,p):
    u = (1,0)
    for _ in range(p):
        u = mul(u,v,d,p)
    return u
for p in (2,3,5):
    pts = list(product(range(p), repeat=2))
    inc = lambda v: (v[0],2*v[1]%p)
    assert all(inc(frob(v,4,p)) == frob(inc(v),1,p) for v in pts)
    print(p, len({inc(v) for v in pts}), frob((0,1),4,p), frob((0,1),1,p))
assert Matrix.diag(1,2).det() == 2
END PYTHON

Return the typed construction, the three-prime calculation and the original prediction table in the same answer. State the verdict for each derivation separately from its prediction.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
