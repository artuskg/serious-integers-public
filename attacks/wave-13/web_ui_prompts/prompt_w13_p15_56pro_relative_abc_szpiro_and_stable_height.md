# W13-P15 · Can absolute abc and Vojta pay the printed relative, Szpiro and abelian-height budgets?

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

Compare `AbcInequalityFields.lean:45-47`, `AbcInequalityFields.lean:57-68`, `AbcInequalityFields.lean:76-85` with `AbcInequalityRelative.lean:25-36`, `AbcInequalityRelative.lean:43-58`, `AbcInequalityRelative.lean:61-68`. For Vojta read `VojtaConjecture.lean:322-325`, `VojtaConjecture.lean:334-359` and `VojtaConjecture.lean:375-387`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Find a new literal implication from existing statements, permitting joint noncircular premises. Start with Fields, Vojta and their conjunction. For $[F:k]=r,\ b=[k:\mathbb Q],\ d=br$, write $D_L=\log|\operatorname{disc}L|/[L:\mathbb Q]$ and $\epsilon=1/(n+1)$. The relative fixed-degree conclusion is
\[
 h(x)\le(1+\epsilon)(\mathrm{rad}(x)+D_F)+C(D_k+(1+\log b)^E),
 \quad H=((r+3)!)^{160}(n+2)^2,\ E=2^H,\ C=2^E .
\]
Two additional all-field slope clauses at their **different printed constants** are needed. The specialization $k=\mathbb Q$ recovers an absolute bound, while $k=F$ keeps $r=1$ as $b$ grows. Write the discriminant tower including the relative different. Test a ramified quadratic extension and a varying base of unbounded degree. Compare the additive term and coefficients of $D_k,D_F$ separately. Attempt to patch the fixed-absolute-degree bound and the all-fields bound by a proved split into parameter regimes. Failure of that coefficient comparison is an obstruction to that particular route.

On $\mathbb P^1\setminus\{0,1,\infty\}$ explicitly instantiate Vojta’s canonical divisor, simple normal crossings boundary, big divisor, local Weil functions, modulus data and truncated count. Track the order of the chosen base field, $r$, exceptional closed set, local heights, additive constant, extension and point. Remove or bound exceptional points quantitatively. Decide precisely when its existential constants can be replaced by the two absolute towers above.

Audit two further whole-file targets. `SzpiroConjecture.lean:48-63`, `SzpiroConjecture.lean:79-87`, `SzpiroConjecture.lean:148-159` and `SzpiroConjecture.lean:175-191` require the field inequality with the tame conductor, computability and the rational bound with its Ogg conductor. The joint Fields + Rationals → SzpiroSharp → Szpiro route already exists. The rational input is `AbcInequalityRationals.lean:15-18` and `AbcInequalityRationals.lean:40-47`, and the sharp receiver is `SzpiroConjectureSharp.lean:236-251`. Recover it as a positive control and seek a *smaller* or independent set of premises. For `HeightConjecture.lean:196-205`, `HeightConjecture.lean:217-236` and `HeightConjecture.lean:279-308`, work through the five final conjuncts covering the semiabelian stable-height bound, dual Néron bound, stable degree, sharp slope (including the lower-example quantifier), and occurrence of varieties in families. Try an elliptic family first, then show exactly which argument extends to all dimensions.

## Python 3.12 + SymPy starter

```python
from sympy import factorial, Rational, symbols, expand

def hcut(r,n):
    return factorial(r+3)**160*(n+2)**2
# Compare exponents beneath both powers of 2 without expanding towers.
for r,b,n in [(1,1,0),(1,6,2),(2,3,1),(3,4,2)]:
    quotient = Rational(hcut(r*b,n),hcut(r,n))
    assert (quotient == 1) == (b == 1)
    print(r,b,n,"ratio > 1", quotient > 1)
r,b,log_base,log_norm_diff = symbols("r b L N",positive=True)
absolute = (r*log_base+log_norm_diff)/(r*b)
assert expand(absolute-log_base/b-log_norm_diff/(r*b)) == 0
assert hcut(2,36*0+40) == factorial(5)**160*42**2
```

## Return

Return a premise-by-conjunct matrix for all three targets. For each successful new arrow show the entire inequality chain, side conditions, constants and any excluded points. For each failed route give a counterexample to the specific weakening or an exact residual inequality. Keep full-file and graph-level verdicts separate.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
