# W14-P01 · A genus-three stable integral model with measured determinants and a pointed form

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Work over ℚ. Try the smooth completion of $y^2+y=x^7-x$, with marked point $(0,0)$ and local parameter $x$. Unlike the symmetric equation $y^2=x^7-1$, this integral equation has a smooth Artin–Schreier chart at 2. At infinity try $u=1/x,\ v=y/x^4$, with $v^2+u^4v=u-u^7$. A candidate genus-three curve with one supplied bad fibre is also acceptable if all its other fibres are controlled. The target includes the extra equation $C.\mathrm{genus}=3$.

1. Glue the two finite flat double-cover charts over the projective line. Prove properness, flatness and geometrically reduced fibres. Over each candidate odd bad prime locate every singular point, compute the split or nonsplit tangent cone and the thickness of its étale local equation. Check the infinity chart also at 2. Identify the archive genus (intersection of stalkwise differential spaces) with three and produce the local Jacobian derivations. Prove `IsStable` for **every** local generator using unit comparison and a power of the relative dualizing sheaf whose nonvanishing locus gives the required affine neighbourhood. State which steps certify a `GlobalModel` over the integers of ℚ itself. See `BogomolovMiyaokaYau.lean:15-46`, `BogomolovMiyaokaYau.lean:105-111`, `BogomolovMiyaokaYau.lean:135-160` and `BogomolovMiyaokaYau.lean:300-301`.
2. With $\theta=dx/(2y+1)$, test $(1,x,x^2)\theta$ and $(1,x,x^2,x^3,x^4,y)\theta^2$ against the actual integral lattices, including wedge indices. At scale 2 compute $w_1,w_2$ and the signed $\kappa=\widehat{\deg}_2-\widehat{\deg}_1$ over ℚ. For degree one use the Hermitian Gram determinant. For degree two the integrals involve an absolute first power and the infimum ranges over all determinant-one complex frames. Seek an exact value or an equality certificate for that infimum. If it resists, give a certified two-sided interval with independent dual-volume lower and admissible-frame upper bounds. Distinguish a period formula, an attained minimum and a quadrature estimate. Compute $\nu,\tau,\delta$ at the bad fibres, proving the required infimum over other models or giving its direction. Test $A=0$ in the four inequalities for this model at $\varepsilon=1$. See `BogomolovMiyaokaYau.lean:162-187`, `BogomolovMiyaokaYau.lean:211-233`, `BogomolovMiyaokaYau.lean:242-251` and `BogomolovMiyaokaYau.lean:271-288`.
3. With the expansion at $(0,0)$ give a nonzero constant coefficient, an actual unit-mass and integral witness, and a bound valid for **all** eligible degree-one forms. Use the evaluation functional on the Gram matrix and finite-place lattices. Aim next at degree two. These are the ground-field `FormsLe` quantifiers. See `SharpMordellConjecture.lean:88-105` and `SharpMordellConjecture.lean:126-127`.
4. Calibrate against the established genus-two 277 curve. Its stable model (#76) and pointed forms (#81) serve different purposes. At scale 2 the audited interval is $-5.3134<\kappa<-3.6079$, $w_2\ge|\det L|$ from a dual test matrix, and $A=0$ works at $\varepsilon=1$. The exact $w_2$ remains open there. For $y^2=x^5-1$ in the fixed pointed control the exact first two thresholds are $-\frac12\log M_5-\log 10$ and $-\log M_5-\log10$, where $M_5=\pi\Gamma(2/5)\Gamma(1/10)/(10\Gamma(3/5)\Gamma(9/10))$. On 277 the mass forces the minimal integer scale $n=3$ for $\theta/n$; at $(-1,0)$ the explicit upper disc bound is $\log(100000/73563)\simeq0.307028$. Do not transfer these normalization or point choices to genus three.

## Python 3.12 + SymPy starter

```python
from sympy import Poly, discriminant, factorint, symbols
x, u, v = symbols("x u v")
branch = 4*x**7 - 4*x + 1
odd_bad = (19, 223, 44909)
assert factorint(discriminant(branch, x)) == {2:12, **{p:1 for p in odd_bad}}
for p in odd_bad:
    f = Poly(branch, x, modulus=p)
    h = f.gcd(f.diff())
    assert h.degree() == 1 and f.exquo(h).gcd(h) == h
    print(p, h.monic().as_expr())
infinity = v**2 + u**4*v - u + u**7
assert infinity.diff(u).subs({u:0, v:0}) == -1
for m in (1, 2):
    poles = [(i,j) for j in range(2) for i in range(9) if 2*i+7*j <= 4*m]
    assert len(poles) == (3 if m == 1 else 6)
    print("frame candidates", m, poles)
```

Return the two chart maps, the bad-fibre and metric tables, one pointed inequality with all constants, and the first unproved identity in each unfinished column.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
