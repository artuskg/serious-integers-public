# W13-P14 · Can a high-degree integer-valued polynomial biject the signed lattice with the integers?

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

The native signed evaluator and `NoIntPairing` are `FueterPolyaConjecture.lean:15-27`. The five leaves are assembled in `FueterPolyaConjecture.lean:267-280`. Read `PolynomialValues.lean:17-22`, `PolynomialValues.lean:47-54`, `BombieriLangConjecture.lean:95-110`, `EffectiveSubspace.lean:61-73` and `FueterPolyaExplicit.lean:11-17` for the available hypotheses.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Prove or refute nonexistence of an $f\in\mathbb Q[X,Y]$ with $\deg_X f,\deg_Y f\ge2$ and $\deg f\ge3$ whose restriction $\mathbb Z^2\to\mathbb Q$ has image exactly $\mathbb Z$ and is injective. Rational coefficients with denominators and all four signed quadrants are essential. A proof for integer coefficients, for $\mathbb N^2$, or solely for definite leading forms leaves cases. The known route from PolynomialValues, Bombieri–Lang and EffectiveSubspace covers the quadrant pairing classification, nonsurjection onto the naturals, rational non-bijection (paper implication), and the explicit rational injectivity threshold. The signed integer clause is the one missing leaf.

Exploit the Newton expansion in $\binom Xi\binom Yj$ forced by integer-valuedness. Give a precise criterion that survives affine unimodular substitutions, tracking finite differences and denominators. Reduce any low single-coordinate degree or quadratic exception needed to promote a restricted theorem to the full signed clause. A shear can change a partial degree. Then attack indefinite leading forms and nonproper real sublevel sets. Try (i) two integral points on an equal-value fibre away from the diagonal, (ii) an omitted integer via local obstructions at denominator-sensitive prime powers, or (iii) a genuine uniform estimate for the number of represented **signed** integers in $[-B,B]$. Specify how large coordinates approximating a real branch at infinity enter the count.

Test an elementary argument against a bijection’s two necessary properties separately. $X+(X+Y)^3$ reaches every integer and has collisions. With $u(t)=2t^2+t$, the Cantor polynomial applied to $(u(X),u(Y))$ gives an injective degree-four integer-valued example with nonnegative range. Neither alone has the forbidden conjunction. For any appeal to Vsemirnov, Lew–Rosenberg, Bombieri–Lang or the Subspace theorem, state the actual theorem, its domain of coefficients, heights and exceptional sets, then prove the specialization supplies either a signed collision or an omitted signed integer. Non-density on an auxiliary variety must intersect the intended integral locus in a way that affects bijectivity.

In particular `FewIfBelow` does not apply to the image $\mathbb Z$. Clearing a denominator alters the target congruence class. Counts of collisions modulo $p^k$ can arise from distinct integer values congruent modulo $p^k$. Prove the passage to equality or use only proved local nonsurjectivity.

Try to activate `FewIfBelow` using a bounded-below polynomial transform $P(f)$. If $f$ were onto $\mathbb Z$, show that a nonconstant $P\in\mathbb Q[T]$ bounded below there has even degree $e\ge2$ and only $O_P(B^{1/e})$ distinct values of absolute size at most $B$. Decide whether any one-variable transform of this form can contradict the printed Landau bound, and seek a genuinely two-variable substitute.

## Python 3.12 + SymPy starter

```python
from sympy import Poly, Rational, symbols, expand

x,y = symbols("x y")
u = lambda t: 2*t*t+t
v,w = u(x),u(y)
G = expand(Rational(1,2)*(v+w)*(v+w+1)+w)
assert Poly(G,x,y).total_degree() == 4
table = [G.subs({x:i,y:j}) for i in range(-4,5) for j in range(-4,5)]
assert len(set(table)) == 81 and min(table) == 0
F = x+(x+y)**3
r,t = symbols("r t")
assert expand(F.subs({x:r-t**3,y:t-r+t**3}, simultaneous=True)) == r
print("injective control range on box", min(table), max(table))
print("two preimages of zero", (0,0), (-1,2))
```

## Return

Give the strongest proved exclusion with all residual cases enumerated, or an explicit bijection with proof of inverse. If the full implication closes, give the exact three-premise arrow and recompute the working minimum (31 to 30 is conditional on the whole file). Mark which of the other four leaves rely on paper input.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
