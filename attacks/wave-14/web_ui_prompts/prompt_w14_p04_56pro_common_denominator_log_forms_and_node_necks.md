# W14-P04 · Does a common denominator control log forms on a polydisc or a nodal neck?

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Take as proved the positive-genus, unmarked one-variable implication in Module 87. For $g>0$, $\operatorname{DiscHeightAt}(g,r,\varepsilon,B)$ gives $\operatorname{HeightWith}(g,r,1+\varepsilon,1+\varepsilon,B+4r)$. On a Laurent algebra whose elements have order at most zero the sharper ring loss is $m[E:F]\bigl(h+\frac12\log(256/\pi)[F:\mathbb Q]\bigr)$. A fixed nonzero $d$ puts $da^j$ in the window algebra for every $a$ and $j$. At a punctured-disc point $\mathrm{ord}(d)+j\,\mathrm{ord}(a)\ge0$ for all $j$ removes a putative pole. Two consecutive pole windows separate characters on radius $1/16$; summing over fibres gives area $\pi/256$. The finite-place three-point lemma gives `IsIntegralForm` for $P(t)(Dt)^m/[t(1-t)]^m$ when $t\ne0,1$ lies in the generated subfield, $\deg P\le m$, and all coefficients have absolute value ≤1. Its proof uses $t/(1-t)$ or $1-t$ according to the valuation. It is a sufficient statement. See `SharpMordellConjecture.lean:44-50`, `SharpMordellConjecture.lean:88-105`, `SharpMordellConjecture.lean:306-310` and `SharpMordellConjecture.lean:667-671`.

1. For marked/polar forms construct the character away from the marked locus, track its separation from that locus, and account for residues or pole cancellation in the mass. Write the candidate implication `PairHeightAt → PoleHeightAt` at the stated loss and prove a new special case with a nonempty marking, or give an explicit obstruction to this extension of the proof. The same denominator for all powers of regular elements does not assert regularity of an allowed polar form. Test nonvanishing at the evaluation point. See `SharpMordellConjecture.lean:178-193`, `SharpMordellConjecture.lean:218-231` and `SharpMordellConjecture.lean:381-389`.
2. Work on the chart $(x,y)$ with boundary $xy=0$. Compute the archive log Jacobian for $(x,xy)$ and for a unimodular change of units. First verify the required `UnitOff` for a specified boundary presentation (e.g. one homogeneous equation cutting the union). Then test a common denominator for all powers, removable poles along every prime divisor, extension across codimension two in a normal analytic chart, and a full-rank holomorphic character map. Produce a correct typed mass estimate in dimension two including its measure, multiplicity and radius or a counterexample to the stated candidate. Try a finite map $(z,w)\mapsto(z,w^2)$ as a rank/multiplicity control. In dimension $n$ a product polydisc has volume $(\pi/256)^n$, conditional on the required map and normalization. `IsLogForm` is a local algebraic sum of products of determinants and contains no mass bound. See `BombieriLangHeights.lean:68-85`, `BombieriLangHeights.lean:91-105` and `BombieriLangHeights.lean:156-165`.
3. On $uv=q$ take the residue-one relative form $du/u=-dv/v$. Integrate its tensor power on $|q|<|u|<1$ with the pushed-forward area measure. Test whether a single denominator can remove its residue at both branches and still preserve the mass estimate uniformly as $q\to0$. Compute the effect of $q=\pi_v^{m_q}$ in a DVR, normalized base change $e$, and distinguish the complex plumbing variable from its arithmetic specialization. Compare the resulting direct or inverse powers of $m_q$ with the literal `nodeSum` and `tau`. Decide separately what proves a local obstruction to the method, what estimates survive after zero residue, and what would imply a global BMY bound. See `BogomolovMiyaokaYau.lean:162-167`, `BogomolovMiyaokaYau.lean:211-225` and `BogomolovMiyaokaYau.lean:242-251`.

## Python 3.12 + SymPy starter

```python
from sympy import Matrix, Rational, cancel, diff, integrate, log, pi, symbols
x, y, z, w = symbols("x y z w", nonzero=True)
def logdet(units):
    return cancel(Matrix([[diff(u,v)/u for v in (x,y)] for u in units]).det())
assert logdet((x,x*y)) == 1/(x*y)
assert logdet((x*y,x)) == -1/(x*y)
assert Matrix([z,w*w]).jacobian((z,w)).det() == 2*w
r, q = symbols("r q", positive=True)
area = integrate(2*pi/r,(r,q,1))
assert area == -2*pi*log(q)
print("neck mass", area, "product submean volume", (pi*Rational(1,256))**2)
```

Return a stepwise transfer table for marked curves, log surfaces and nodes. For each failed step give an equation or counterexample and the weakest additional hypothesis you can prove sufficient.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
