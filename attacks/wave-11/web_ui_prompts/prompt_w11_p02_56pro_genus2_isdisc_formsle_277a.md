# W11-P02 · Adelic discs and pluriform mass on the curve of discriminant 277

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin a1f8204efc9bc85090e2a433366e53f8a6cf302a.
TAR SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
Archive lines refer to statements_only.tar, extracted under statements_only/statements_only/.
Wiki v14 covers B01–B244. Gate-B audits #21 and #22 bring the module census to 72/72.
Wiki v14 evidence at wiki/pages/10-verified-building-blocks.md:1077–1081 and 1406–1408.

Construct a pointed genus-two example with all five pole witnesses, the mass of a nonzero
form, and an actual bound for the universal FormsLe sum. Give local radius bounds at 2 and
277. Use 277.a.277.1 as the target and y²=x⁵−1 as the CM control. Identify the ℚ(ζ₅)-action on
its Jacobian.

## The two pointed algebras

On 277.a.277.1 write F=y²+h(x)y+x²+x, h=x³+x²+x+1. Mark P=(−1,0). F_x(P)=−1, so t=y is a
parameter even at 2 and 277 on this section. Use U=1/(x+1), V=y/(x+1)³. The function field
satisfies V²+(1−2U+2U²)V+U⁴−U⁵=0. Verify the only poles of U,V are at P. Their orders there
are −2,−5. Prove that ℚ[U,V] is the full algebra regular off P.

For the control mark its unique infinity and take t=x²/y. Check pole semigroup ⟨2,5⟩ in both
models. B185 and B236 locate the target's nonsplit node at (22,101) modulo 277. The
completed-square sextic h²−4(x²+x) has discriminant 2¹²·277. A factor 2¹² in that discriminant
requires a separate analysis in characteristic two.

## Archive obligations

SharpMordellConjecture.lean:44–54 requires smooth pointed algebra, two pole gaps, correct
scaling of every leading coefficient and monic bounded series for k=4,5,6,7,8. Try
U²,V,U³,UV,U⁴ with lower-pole corrections at the complex place.
SharpMordellConjecture.lean:56–60 requires one extension E/ℚ for the adelic family.

SharpMordellConjecture.lean:88–105 defines IsPluriform, IsIntegralForm, HasUnitMass and
FormsLe. Here the last is a bound on all independent local choices with nonzero constant
coefficients, mass ≤1 at each embedding, universal valuation-ring integrality and finite
exceptional support.

Its left side is the raw sum. The factor m[E:F] occurs in HeightWith at
SharpMordellConjecture.lean:306–310.

## Radii

Lift x=−1+t²+⋯ using the integral implicit equation. Bound coefficients of 1/(x+1) and V after
removing poles by orders 2 and 5. Prove integrality for the entire recursion. Test μ=1 at
every finite prime simultaneously. Give analogous algebraic recursions at the control.

At 2 and 277 vary the scale and triangular basis. Exhibit a larger scale or a necessary upper
bound. Give the allowable valuation group, base extension and normalization |p|=1/p on ℚ.
Separate a local disc around P from smooth good reduction of the entire affine algebra.

At infinity use a rational contraction box on the smooth branch and a rational scaling t=μs.
Choose R>1 for the pole-cleared functions. Give a uniform bound on |s|=R, a cutoff and the
exact prefix. The outcome should include at least one all-place HeightLe value or a precise
missing place.

## Forms, universal bound and mass

B169 and B212 give dimensions 2,3,5,7 for H⁰(mK), m=1,2,3,4, not for L(kP). With
ω=dU/(2V+1−2U+2U²), derive a basis from ord_P(ω) and the two pole generators. Use Uⁱωᵐ and
UʲVωᵐ subject to the pole cutoff. Identify the nonzero evaluation functional at P. For the
control replace (U,V) by (x,y) and use ω=dx/(2y). Handle primes 2 and 5 in its own model.

For one m give explicit φ,a,b in the pointed algebra, b≠0, with bη=a(φ′)ᵐ. Compute the
integral over complex φ-fibres of |a/b|^(2/m), with Lebesgue area. Prove convergence at branch
values and infinity. Give an explicit nonzero rational scalar with mass ≤1. For a uniform
upper bound estimate the evaluation functional on that entire mass ball.

At finite places verify ∀ valuation rings O over the prescribed restriction, ∃ u in the
generated field with val_O(η)≤val_O(u′/u)ᵐ. A sufficient integrality certificate for one basis
vector constructs an example. Bounding all integral vectors requires a necessary constraint as
well.

Assemble the local upper bounds for at least m=1. State exactly what extends to m=2,3,4.

## Exact controls and output

```python
import sympy as s
x, U, V = s.symbols("x U V")
h = x**3+x**2+x+1
D = h**2-4*(x*x+x)
assert s.discriminant(D,x) == 2**12*277
assert s.cancel(U**3*h.subs(x,1/U-1)) == 2*U**2-2*U+1
ranks = [sum(2*i+5*j <= 2*m for j in (0,1) for i in range(m+1))
         for m in range(1,5)]
assert ranks == [2,3,5,7]
```

Extend the code to produce prefix coefficients, recurrence certificates and the branch
estimates. Return a place-by-place table for both curves, a basis table and one nonzero
unit-mass witness. For each proposed FormsLe height give its quantifiers and a lower test from
an admissible family.

Record the interval if the optimal radii or mass normalization remain undetermined.

## Return contract

Pure-Mathematical Filter Rule. Reject a route only by a contradiction, counterexample
or proved obstruction with stated hypotheses. A timeout or missing library leaves it OPEN.
DO NOT write uncompiled Lean. Give mathematical proofs and executable Python/SymPy only.
Use PROVED / COMPUTED / REFUTED / OPEN for each conclusion. State hypotheses for PROVED,
the exact domain and replay for COMPUTED, a witness for REFUTED, and the first gap for OPEN.
Label unexecuted code as such. Include the input, checks and exact output of executed work.
