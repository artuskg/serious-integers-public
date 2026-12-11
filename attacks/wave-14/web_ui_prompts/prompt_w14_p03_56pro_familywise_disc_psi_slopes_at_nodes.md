# W14-P03 · Disc and cotangent heights along three nodal families

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Compare two heights on the very same specialization. In the archive a pair consists of a smooth curve, a distinguished point $x$ and a disjoint divisor set $\Delta$; `degree` counts $\Delta$ with residue degrees. For `DiscIsPsi` the parameter $n$ satisfies $\deg\Delta=n-1$ and $3<2g+n$. For the one-sided comparison with $m=\deg\Delta$ it is $2<2g+m$. Thus $\mathcal M_{1,1}$ with only the distinguished section is a boundary control outside both ranges. Run that calculation and the actual genus-one comparison with one additional disjoint section. $\mathcal M_{2,1}$ with $\Delta=\varnothing$ is in range. See `SharpMordellConjecture.lean:331-350`, `SharpMordellConjecture.lean:638-651`, `SharpMordellConjecture.lean:686-703` and `SharpMordellConjecture.lean:727-733`.

Use the Legendre pencil $y^2=x(x-1)(x-\lambda)$ at $\lambda=0,1,\infty$, the Frey family $y^2=x(x-a)(x+b)$ with $\lambda=-b/a$ and the resulting quadratic twist tracked, and the odd-degree genus-two pencil $y^2=x^5+tx+1$. Mark infinity and, for the in-range elliptic calculation, add $(0,0)$ to $\Delta$. Follow that section on the stable pointed model when roots collide. For the genus-two pencil choose a root $r^5=1/4$ and $t_*=-5r^4$, so the collision occurs at a specified place on the base. Give the change at infinity after semistable base change if necessary.

1. Build a proper nodal family over a proper ℚ-base, after an explicit finite cover if needed; construct `PointedFamily` and the section/divisor with its required étaleness. Write a presentation $(s,r',k)$ of the log bundle and a fibre-height formula $w=(h(a')-h(b'))/(k[E:\mathbb Q])$. State the open part of the base to which every comparison applies. A bare rational map to the $j$-line supplies the singularity test; its degree alone does not produce this presentation. See `SharpMordellConjecture.lean:495-515`, `SharpMordellConjecture.lean:529-540` and `SharpMordellConjecture.lean:604-614`.
2. Compute the local exponents of a plumbing parameter and the leading logs of the local disc and $\psi$ contributions for a specified chart and metric, including possible $\log(-\log|q|)$ terms. If the disc height is assembled from independently optimized local radii, prove their simultaneous realization over one number field or give bounds valid for the global infimum. Then choose algebraic specializations, e.g. $\lambda=1/N,1-1/N,N$ or $t=t_*+1/N$ over a fixed number field, with $N$ on a specified infinite sequence. Sum all finite and infinite places. Give both coefficient and sign of divergence with respect to a declared parameter ($-\log|q|$ locally, $\log N$ globally). Smoothness of a complex fibre does not control its finite contribution; for the Frey family isolate the twist cost.
3. For a fixed presentation prove or test each direction. In `WeilOfDiscs` every feasible disc bound $h$ satisfies $w\le h+c_1$. In `DiscsOfWeil` the assertion is $P.\mathrm{DiscLe}(w+c_2)$. The constants may depend on the family/presentation and must be uniform in all its eligible specializations in the assertion you claim. Justify nonemptiness and a lower bound before replacing a feasible bound by its real infimum; `Least` is a separate statement. Record the slope of $h_{\rm disc}-w$ as well as the two individual slopes. If a calculation covers only your sequence, state the smaller quantifier and test the complementary boundary divisors. One genuine unbounded difference on eligible fibres defeats the proposed bounded comparison there. See `SharpMordellConjecture.lean:644-651` and `SharpMordellConjecture.lean:759-764`.

## Python 3.12 + SymPy starter

```python
from sympy import Poly, cancel, discriminant, factor, symbols
x, l, t, a, b, z = symbols("x l t a b z")
L = x*(x-1)*(x-l)
assert factor(discriminant(L,x)) == l**2*(l-1)**2
j = 256*(1-l+l*l)**3/(l*l*(1-l)**2)
for change in (z,1-z,1/z):
    assert cancel(j.subs(l, change)*z*z).limit(z,0) == 256
assert cancel((x*(x-a)*(x+b)).subs(x,a*z)/a**3 - L.subs({x:z,l:-b/a})) == 0
D = discriminant(x**5+t*x+1,x)
assert D == 256*t**5+3125 and Poly(D,t).gcd(Poly(D,t).diff()).degree() == 0
print("branch discriminants", factor(discriminant(L,x)), D)
```

Return a table by family, specialization, place, marking, two local/global slopes and comparison direction. For every claimed uniform bound give its field and parameter dependence and the verified model or presentation.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
