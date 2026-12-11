# W13-P03 · Unrestricted chart radii on 11a1 and the marked genus-two curve of discriminant 277

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

Use `SharpMordellConjecture.lean:44-60` and `SharpMordellConjecture.lean:88-105`. A chart preserves order and scales the leading coefficient of **every** element by $\mu^{\rm ord}$. For each $k=2g,\ldots,4g$ there is a monic order $-k$ witness in the target span with every coefficient of modulus at most one. `HeightLe` requires one number field and local witnesses at all its places.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

On $11a1:y^2+y=x^3-x^2-10x-20$ mark infinity and normalize by $t=-x/y$. In $x=\wp(z)+1/3,\ 2y+1=\wp'(z)$, one has $t=z+O(z^2)$, $g_2=124/3,\ g_3=2501/27$. For $z=\mu s$, take $f_2=\mu^2\wp(\mu s)$, $f_3=-\mu^3\wp'(\mu s)/2$ and $f_4=f_2^2-\text{constant}$. The order-three coefficient $2c_3\mu^6$, $c_3=2501/756$, gives the exact scalar-uniformizer class optimum $(378/2501)^{1/6}$. Radius $729/1000$ gives $h\le\log(1000/729)=0.31608\ldots$ with finite radii one. For a class-independent ceiling start at $|\mu|^4|c_4|\le495$, $c_4=496$. Seek a strict improvement on either endpoint. Compare arbitrary rational-function reparametrizations and formal complex charts, allow all monic lower-order corrections, and specify coefficient fields. Prove an infinite-tail estimate and admissibility for a constructive bound, or eliminate every formal jet compatible with a proposed larger radius. Convert local radii to heights only after controlling the other places and all embeddings.

On $277.a.277.1$ use $y^2+(x^3+x^2+x+1)y+x^2+x=0$, marked $(0,0)$ on the branch $y(0)=0$, with local parameter $x$. Put $u=1/x$, $a=(y+1)u^3+1$, $b=au$, $c=(b+1)u$. Their pole orders are 3,4,5 and $A=\mathbb Q[a,b,c]$ has normal form $P(a)+Q(a)b+R(a)c$. Module 81 gives finite radii one, infinite radius $1/8$ via $b,c,a^2,ab,b^2$, and unrestricted `HeightLe` at $\log 8$. The separate all-degree forms estimate is $\frac m2\log(9/\pi)$, with $\log(7/\pi)$ for $m=2$. On scalar charts $x=\mu s$ an order-four witness supplies bounded coefficients $S,T,U$ with $2\mu^2+S\mu+T=0$ and $3\mu^5+S\mu^4-U=0$, giving $0\le h_{\rm scalar}\le\log8$.

Construct an explicit **unrestricted** height bracket for $\inf\{h:{\rm HeightLe}(2,A,h)\}$. Try eliminating free jets of $x=\mu s(1+q_1s+q_2s^2+\cdots)$ jointly with the lower-pole freedom in all five witnesses. Show which coefficient equations survive this change, or use a nonzero normalized pluriform with an independently justified reverse local inequality. Test finite primes including 2,3,277 and arbitrary common extension fields. A local archimedean upper radius, a rational-chart calculation, and a global lower height are three distinct conclusions.

For a concrete lower-height attempt take $\theta=dx/(2y+H(x))$, $H=1+x+x^2+x^3$. Its leading coefficient is one and it is integral at every prime in the marked lattice. Bound its total complex mass from above by controlling $2\int_{\mathbb C}|H(x)^2-4x^2-4x|^{-1}\,dA$. Justify the change from the degree-two map $x$ to a finite-map witness belonging to $A$ as required by `HasUnitMass`. If this produces an explicit admissible multiple, prove how its evaluation bounds arbitrary disc radii locally and then after base change. The sum over the two sheets and the direction of the inequality both matter.

## Python 3.12 + SymPy starter

```python
from sympy import Rational as Q, symbols, expand, log, N

x = symbols("x")
H = 1+x+x**2+x**3
mu = Q(729,1000)
c3 = Q(2501,756)
assert 2*c3*mu**6 < 1 < 2*c3*Q(73,100)**6
y = 0
for j in range(1, 10):
    residual = expand(y*y + H*y + x*x + x).coeff(x,j)
    y -= residual*x**j   # partial derivative with respect to y is 1 at (0,0)
assert all(expand(y*y+H*y+x*x+x).coeff(x,j) == 0 for j in range(10))
a = (y+1)/x**3 + 1
b = a/x
c = (b+1)/x
assert [expand(f).as_leading_term(x) for f in (b,c,a*a,a*b,b*b)] == [x**-k for k in range(4,9)]
print(y, N(-log(mu),12), N(log(Q(2501,378))/6,12))
```

## Return

Give two separate radius-and-height tables, with exact endpoints, chart class, local/global scope and evidence for each. For genus two, give a concrete obstruction to escaping any claimed lower endpoint by changing the parameter or extension field.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
