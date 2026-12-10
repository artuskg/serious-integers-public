# W12-P14 · Evaluate κ, the marked forms heights and the ψ-line on two genus-two curves

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Evaluate the archive's surface and pointed-curve quantities for the following two curves.
Give exact finite-place data and certified archimedean intervals wherever a closed form is
unavailable. κ and a marked ψ-height measure different objects on the same arithmetic family.

## Fix models, marks and normalizations

C: y²+h(x)y+x²+x=0 with h=(x+1)(x²+1), the curve 277.a.277.1 over ℚ.
Use P=(0,0), parameter x at P, w=2y+h, D=h²−4(x²+x), θ=dx/w.
At infinity use u=1/x, v=y/x³ as the second integral chart. State the transition of θ.
Control C₅: y²=x⁵−1 over ℚ, marked at its point at infinity, parameter x²/y.
Use θ₅=dx/(2y). Show which regular one-form is nonzero at this mark.
Test the bad primes at 2 and 5 independently. If a stable model requires an extension,
identify the field, ramification and [E:F] and declare the base used for each ν and τ.

`BogomolovMiyaokaYau.lean:146–160` defines IsModel, IsGenerator and IsStable.
`BogomolovMiyaokaYau.lean:162–187` specifies the integral, wedgeNorm, frame and detDegree.
`BogomolovMiyaokaYau.lean:242–251` distinguishes count, reciprocal thickness and weighted sum.
`BogomolovMiyaokaYau.lean:280–288` uses κ=(detDegree₂−detDegree₁)/[E:F] at volume scale 2.
`attacks/wave-11/astra_w11_bmy_globalmodel_277a.md:3–11` supplies the stable-model control;
`attacks/wave-11/astra_w11_bmy_globalmodel_277a.md:35–37` describes its scope.
`attacks/wave-11/astra_w11_full_hindsight_rereview.md:9–25` supplies the fixed marked forms bound.

## Finite geometry and integral frames

Chart-test the bad fibre of C, including the dyadic chart in its original long equation.
At 277 the repeated branch root is x=22 and the singular point is (22,101) modulo 277.
Prove its local thickness and see whether branches split. Count *geometric* nodes.
Derive ν=1, τ=5/3 at 277 and zero elsewhere, or exhibit a competing admissible model.
Prove attainment of the infimum over all models and compare to the inserted fallback 2g−2.
Calculate δ including log 277. Distinguish an empty model set from a smooth reduction.
In degrees m=1,…,4 test the saturated lattice
(ℤ[x]_{≤m}+yℤ[x]_{≤m−3})θ^m on C; interpret a negative degree window as zero.
Show which lattices compute GlobalSections and which satisfy the local IsIntegralForm test.
Calculate the ranks and the evaluation ideal at P over every finite place.
For wedgeIndex=1 give an actual integral basis and prove saturation, including the bad primes.
A frame consisting of independent multiples can have nonunit index. Test such a frame.

## Mass and degree with certified error

At m=1 express the determinant via a positive Hermitian period matrix with volume scale 2.
At m=2 the mass of Q(x)θ² on C is 2∫_ℂ|Q(x)|/|D(x)| d²x in the unit-volume convention.
Derive the factor from both sheets and restore the BMY factor of 2 before evaluating the infimum.
For the determinant-one optimization give a tested upper frame and an all-frames lower bound.
Use analytic estimates or interval quadrature with root isolation, charts at branch points
and a controlled tail at infinity. State the accuracy of each resulting endpoint.
The pinned report records an earlier interval for C at
`attacks/wave-11/astra_w11_full_hindsight_rereview.md:90`. Its stated enclosure is
−5.46315236<κ<−3.32455458. Verify or improve it with the same scale, including log wedgeIndex.
At m=3,4 separate an L^{2/m} unit ball from a Hilbert norm. For C₅ exploit the order-five
action to simplify periods; orthogonality for m=1 does not diagonalize a nonquadratic mass.
Give all four specialized BoundsWith inequalities at g=2, ε=1. Retain the field discriminant.

## Marked point versus moduli height

`SharpMordellConjecture.lean:88–105` defines the actual FormsLe per-place evaluations.
For m=1,…,4 compute the best known endpoint at P for each curve, with a lower witness
and a rigorous upper bound. On C compare m/2 log(9/π) and at m=2 log(7/π).
`SharpMordellConjecture.lean:604–614` requires a uniform family/presentation for IsPsiHeight.
Use n=1 for the single mark. Choose a presentation and justify its scope and additive constant.
If a canonical numerical ψ-height is underdetermined, prove the ambiguity, give a normalized
representative, and compare point evaluations under a specified change of parameter.
Include a nontrivial field extension to test normalization, saturation and bad-fibre terms.

## Exact algebraic starter

```python
from sympy import symbols, diff, discriminant, expand
x,y = symbols("x y")
h = (x+1)*(x*x+1)
F,D = y*y+h*y+x*x+x, expand(h*h-4*(x*x+x))
assert discriminant(D,x) == 2**12*277
at = {x:22,y:101}
assert all(int(f.subs(at))%277 == 0 for f in (F,diff(F,x),diff(F,y)))
assert int(F.subs(at))%277**2 != 0
assert [m+1+max(0,m-2) for m in range(1,5)] == [2,3,5,7]
assert discriminant(x**5-1,x) == 5**5
```

Return a table per curve, specifying fields, scales, models and marks, and attach exact
code or certified bounds for every numerical verdict. An inequality on one curve has a
different quantifier from existence of a bound uniform across curves and base fields.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
