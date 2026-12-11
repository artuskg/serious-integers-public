# W13-P04 · The T1 extremum on the two lemniscatic Weierstrass models

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

Use `SharpMordellConjecture.lean:44-60`. The local problem uses the `IsDisc 1` window $k=2,3,4$ at infinity. Work with the additive uniformizer having derivative $dx/(2y)$ and tangent normalization $t=-x/y=z+O(z^2)$.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Write $E_a:y^2=x^3-a x$, $a=1,2$, and $M_a=\sup|\mu|^4$ in this normalization. The T1 certificate $251/100$, the stronger chart $6751/2500$ and the ceiling $495/96$ belong to **$E_2$**, with $c_4=96$. The stronger certificate uses exact low coefficients and numerical contour bounds with slack. Make its tail rigorous if relying on it. The general ceiling is $|\mu|^4|c_4|\le495$ and $c_4(E_1)=48$. First transfer the entire feasible set in both directions via $(x_2,y_2)=(u^2x_1,u^3y_1)$, $u^4=2$, tracking the change in $t,\omega$ and monic witnesses. Establish the corresponding bracket for the requested $E_1$. Compare the complex relaxation with the supremum over embeddings of number fields allowed in heights. Specify where algebraicity of coefficients enters.

Move an endpoint, preferably by a certified complex non-equivariant chart or an outer bound applying to every chart. On $E_2$ write $z=\mu s/U(s)$, $U(0)=1$, rotate in the complex relaxation so $M=\mu^4>0$. If $z^2\wp(z)=1+\sum_{j\ge1}e_j z^{4j}$, use
\[
 X=U^2+\sum e_jM^js^{4j}U^{2-4j},\quad
 Y=U^3-\sum(2j-1)e_jM^js^{4j}U^{3-4j}.
\]
After multiplying by $s^k$, the monic witnesses have numerators $X,\;Y+\alpha sX,\;X^2+\beta sY+\gamma s^2X$ modulo free constants at powers $s^2,s^3,s^4$. All remaining coefficients have modulus at most one. Explain completeness of this parametrization or the smaller domain you cover. Enforce pole avoidance in a certificate by separation of roots, a certified winding count, or interval bounds on a contour. For an exclusion, include all freely adjustable coefficients, including complex phases. A local optimizer does not certify a supremum.

Use a polynomial and a rational or uniformizing ansatz, and compute a dual obstruction from finite coefficient bodies or an extremal principle. Compare with the numerical $E_2$ range near $2.718$ only as a search direction. Test a period-based closed form using the lemniscatic period or $\Gamma(1/4)$ with its scale fixed. A decimal match does not imply the identity. If compactness proves attainment only in an analytic completion, identify that completion.

Test the passage from optimized jets to infinite order. Do nested closed feasible sets of initial jets have compact fibres in a fixed normalization, and does a compatible infinite jet define every witness in the literal target span? Prove a convergence or separation theorem for these relaxations and test algebraic approximation with slack. A rational ansatz here parametrizes the change of the local variable. Use Riemann–Hurwitz to check the alternative interpretation as a global rational map from the projective line.

## Python 3.12 + SymPy starter

```python
from sympy import symbols, Rational as Q, expand, solve

z, a, A, B = symbols("z a A B")
wp = z**-2 + A*z**2 + B*z**6
identity = expand(wp.diff(z)**2 - 4*wp**3 + 4*a*wp)
coeff = solve([identity.coeff(z,-2), identity.coeff(z,2)], (A,B), dict=True)[0]
assert coeff == {A:a/5, B:a**2/75}
lo2, hi2 = Q(6751,2500), Q(495,96)
assert Q(251,100) < lo2 < hi2
print("scale-transformed endpoints to test", 2*lo2, 2*hi2)
print("invariant size", (48*2*lo2, 96*lo2), "uniformizer coefficients", coeff)
```

## Return

Report bounds in each normalization and evidence for strict improvement. Supply exact coefficients or a replayable interval certificate for any new bound, and distinguish the two attainment questions from the numerical search.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
