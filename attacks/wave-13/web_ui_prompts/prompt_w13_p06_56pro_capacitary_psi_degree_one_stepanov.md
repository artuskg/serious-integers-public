# W13-P06 · Does a capacitary cotangent metric yield a degree-one Stepanov estimate?

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

Consult `SharpMordellConjecture.lean:638-651`, `SharpMordellConjecture.lean:696-703` and `SharpMordellConjecture.lean:727-729` for the presentations, infimum and comparison heights. Use `ArtinHolomorphy.lean:27-40` and `ExtendedRiemannHypothesis.lean:8-12` for the local and global analytic signatures.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Test the capacitary metric of Bost and Chambert-Loir (their article on analytic curves in algebraic varieties over number fields, DOI 10.1007/978-0-8176-4745-2_3). For a pointed analytic domain and coordinate $t=\mu_v z+O(z^2)$, normalize the cotangent by $\|a(dt)^m\|_v=|a\mu_v^m|_v$. Define the Green function or capacity that produces it, its transformation law and the admissible domains at good and bad places. Is its adelic degree the infimum over the archive's monic Laurent windows? Address simultaneous realizability over one number field, finite support, positivity/finite GLB, $n-1$ marks and both directions of comparison with **every** allowed Weil family. State the family-dependent bounded term before varying fields or points.

Make a noncircular Stepanov attempt on the same metrized sections. Specify the filtered section space, multiplicity constraints, integral model, nonzero section, degree and total height. Exhibit a prime-by-prime contribution and a coercive global inequality for degree-one primes. For a degree-$d$ field the higher powers in $\psi_K(X)$ cost $O(d\sqrt X)$ by elementary Chebyshev bounds. The unresolved scalar target is $\theta_K^{(1)}(X)-X=O_K(\sqrt X\,\log^{O(1)}(2X))$. Specify uniformity in the discriminant for a varying family. Do not use ERH, a square-root trace inequality, or a prime distribution theorem of equivalent strength to pay the error.

Use two different readouts. For $11a1:y^2+y=x^3-x^2-10x-20$, $a_p=p+1-\#E(\mathbb F_p)$. Test the normalized signed sum $\sum_{p\le X}^{\rm good}(a_p/\sqrt p)\log p$ and account separately for bad $p=11$ and higher powers. For the totally real $A_5$ splitting field of $h=x^5-x^4-18x^3-15x^2+13x+3$, discriminant of this quintic polynomial $41959^2$, use the difference of the two five-cycle indicators. Swapping their orientation fixes permutation zeta data. Show where the extra signed representation enters the metric or section, test a good five-cycle prime and its square, and use inertia invariants at ramification. A subfield zeta comparison by itself misses that sign. Distinguish each of these two estimates from ERH for every number field.

Try a pair of realizations with identical admissible radii and unsigned determinants but opposite oriented readout. Prove what that counterexample rules out about any construction functorial in the metric alone, and whether adding a flat coefficient system repairs it without losing the global height estimate. Give descent and compatibility of two prime modifications, e.g. 5 and 7.

## Python 3.12 + SymPy starter

```python
from sympy import Poly, discriminant, symbols

x = symbols("x")
h = x**5-x**4-18*x**3-15*x**2+13*x+3
assert discriminant(h,x) == 41959**2
for p in (5,7,13,17):
    count = 1 + sum((v*v+v-u**3+u*u+10*u+20) % p == 0
                    for u in range(p) for v in range(p))
    trace = p+1-count
    degrees = sorted(f.degree() for f,e in Poly(h,x,modulus=p).factor_list()[1]
                     for _ in range(e))
    if p in (5,7):
        assert degrees == [5]
    print(p, "a_p", trace, "trace of square", trace**2-2*p, degrees)
```

## Return

Return a proof or sharply scoped obstruction for the metric comparison, the degree-one estimate and the common geometry. Give the best unconditional bound actually derived from the section and identify the first estimate that requires new mathematics.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
