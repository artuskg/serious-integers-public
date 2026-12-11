# W14-P02 · Which top-form height does an elliptic period or a product actually compute?

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Use $E_0:y^2=x^3-2x$, $E_{11}:y^2+y=x^3-x^2-10x-20$ (11a1) and $A=E_0\times E_0$. As an independent surface test use $J=\operatorname{Jac}(C)$ for $C:y^2+(x^3+x^2+x+1)y+x^2+x=0$ of discriminant 277. Supply a complete surface witness at least for $A$, and identify precisely how far the descent from $C^2$ to $J$ can be justified. Work through the two named files directly. Their separate top-form structures and distinct real/extended-real height expressions need explicitly typed identifications.

1. Over ℚ let $K$ be the appropriate function field. On each elliptic curve take $R=\mathbb Q[x,y,(2y+a_1x+a_3)^{-1}]$ inside $K$, coordinate $x$ and coefficient $(2y+a_1x+a_3)^{-1}$. Exhibit finite generation, fraction field, transcendence basis and nonzero coefficient. Calculate `archSqNorm` as its fibre sum over $x$, accounting for the omitted set and the factor relating planar Lebesgue measure, $(i/2)\omega\wedge\bar\omega$ and your period lattice covolume. Give exact integrals or period formulas plus certified numerical intervals. Prove positivity/finiteness. For the product construct the localized tensor chart, justify Tonelli and identify the finite multiplier ideal separately. On $J$ test Abel–Jacobi via the symmetric square, its generic degree from $C^2$, the ramification/diagonal and the determinant of the two differentials. See `HeightConjecture.lean:17-45` and `LangSilvermanConjecture.lean:17-35`.
2. Compute the good-place ideals and the bad terms at 2, 11 and, for $J$, 277. Identify valuations of the multiplier after a stated extension giving semistable reduction. Show where all smooth places / all model stalks enter. For $c\omega$ track $I\mapsto c^{-1}I$ and the archimedean $|c|^2$ factor. Reassemble `DegreeBelow`, the eventual set of bounds and its infimum, and separately `finLogNorm` and `relFaltingsHeight`, which has a sum over embeddings without an overall division by field degree. A computation in one selected DVR alone cannot justify a universal local extremum. See `HeightConjecture.lean:151-162`, `HeightConjecture.lean:179-205`, `HeightConjecture.lean:279-292` and `LangSilvermanConjecture.lean:39-56`, `LangSilvermanConjecture.lean:64-92`.
3. Tabulate the literal stable top-form height, the classically normalized stable Faltings height with your convention, and the pointed disc height at infinity with fixed expansion $-x/y$. List which expressions are equal, differ by a calculated shift, or admit only a one-sided comparison. The disc object is typed on pointed curves. Specify what object on a surface a comparison uses, and the pullback or product law it requires. Controls are $|\mu|^6|c_6|\le16487$ on the genus-one complex discs, and $h_{\rm disc}(11a1)\ge\frac14\log(496/495)>0$. The separate $E_0$ disc radius satisfies $6751/2500\le|\mu|_{\rm sup}^4\le165/32$. See `SharpMordellConjecture.lean:44-60`.
4. Try $P=(-1,1)$ on $E_0$ and a Weierstrass embedding for a Lang–Silverman instance. For the archive's saturation condition, show that multiples of a nontorsion point meet every nonempty open of the elliptic curve. Contrast with $(0,0)$ of order two. Verify the native generation condition, canonical-height normalization, and which inequalities of `Below` your top-form calculation supports. Compare a torsion point and a positive-rank generator, including the subgroup condition; spell out vacuous implications. See `LangSilvermanConjecture.lean:306-342` and `LangSilvermanConjecture.lean:352-377`.

## Python 3.12 + SymPy starter

```python
from sympy import Rational, discriminant, factorint, log, simplify, symbols
x = symbols("x")
# With a1=0, completing the square gives (2y+a3)^2 = D(x).
examples = [("E0",4*(x**3-2*x),512), ("11a1",4*(x**3-x**2-10*x-20)+1,-11**5)]
for name, branch, delta in examples:
    assert discriminant(branch,x) == 16*delta
    print(name, factorint(delta))
area, norm = symbols("area norm", positive=True)
for c in (Rational(3,5), Rational(7,2)):
    change = -log(norm/c) - log(c*c*area)/2 + log(norm) + log(area)/2
    assert simplify(change.expand(log=True)) == 0
print("scalar cancellation and product archimedean factor", area**2)
```

Return an explicit record for each curve and surface with coordinates, coefficient, period, multiplier ideal, local and global quantifiers, exact expressions or intervals, and the specific witnessed Lang–Silverman inequality.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
