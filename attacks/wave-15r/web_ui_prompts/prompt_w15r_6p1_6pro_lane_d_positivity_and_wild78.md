# W15R-6P1 · P0 · Lane D · Which positivity theorem pays for the radius product?

GPT-6 Pro · Pure mathematics · Source pin `9854b62144bcb2d032233ff0bdd333c316e7e2d9`. Use the attached original `statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All source citations below give inclusive lines in its `statements_only/NAME.lean` members.

Which exact sign theorem, on which space and for which metrized line, forces slope $1+\varepsilon$ in the **lower** bound on $\sum_v\log\rho_v$? Produce a theorem and its proof, or a counterexample to a precise necessary step. The decisive test is whether it can pay the pair conductor while seeing the wild integral lattice at the original field.

**Two predictions to test before choosing a proof.** Rival 1 predicts one construction supplies the Diophantine sign, a signed Frobenius pairing for a global Stepanov estimate, and a modification compatible with composition of legs. Exhibit a common pairing or curvature class and one nonzero off-diagonal term whose sign survives base change. Opposite analytic orientations on the same metrized data refute a proposed readout that identifies them. Rival 2 predicts the Diophantine sign already on the marked cotangent line, with a field-dependent finite integral structure. The analytic and absolute-shtuka mechanisms then require additional data. A proof using the cotangent line alone plus a pair of indistinguishable metrized inputs with distinguishable signed traces cuts the metric-only common construction. A forced signed readout from that very line cuts the asserted need for an independent analytic input. A slope bound in isolation leaves both broad rivals alive.

### The geometric theorem to prove

1. Write the arithmetic target first. For $F/\mathbb Q$ and a pair $(C,x,\Delta)$ with $[F:\mathbb Q],\ g+\deg\Delta\le s$, put $\varepsilon_s=1/(s+1)$, $c(P)=(\sum_{v\in P.\mathrm{bad}}\log Nv+\log|D_F|)/[F:\mathbb Q]$. Goodness requires a smooth proper model carrying an étale closed marked locus **including** $x$. For each expansion and ideal in positive genus, a single finite field $E/F$ must split the divisor and support admissible radii simultaneously. With normalized finite absolute values and infinite multiplicities the required inequality is
   $$
   \sum_{w\mid\infty}m_w\log\rho_w+\sum_{w\nmid\infty}\log\rho_w
   \ \ge\ -[E:\mathbb Q]\big((1+\varepsilon_s)c(P)+G(s)\big).
   $$
   The printed arithmetic budget is $G(s)=\mathrm{ack}(19,s+5)$. Finite nonunit support, coefficient bounds at orders $2g,\ldots,4g$, and bounded evaluations at *all* marks for the same monic witnesses belong to the conclusion. The line branch bounds the height of the vector of pairwise differences for every eligible polynomial splitting. Trace the two branches through `SharpMordellConjecture.lean:178-198`, `SharpMordellConjecture.lean:294-295`, `SharpMordellConjecture.lean:326-349`, `SharpMordellConjecture.lean:616-625`, and `SharpMordellConjecture.lean:638-654`.

2. Prove the following function-field version, including the radius witnesses. Fix a finite map $B\to\mathbf P^1_{\mathbb C}$ of smooth projective connected curves. Take $F=\mathbb C(B)$, $d=[F:\mathbb C(t)]\le s$, all geometric places with $|u|_b=\exp(-\mathrm{ord}_b u)$, and
   $$
   c_B(P)=\frac{\deg\mathrm{Diff}(B/\mathbf P^1)+\#S_{\rm pair}}{d}.
   $$
   Here $S_{\rm pair}$ is the reduced set where the marked pair fails the above good-reduction test. Replacing the different by $2g(B)-2$ subtracts exactly 2 after normalization. Define $\mathrm{DiscLe}_{\rm ff}$ by the two archive clauses, using divisor-degree projective height for the difference vector and $[E:\mathbb C(t)]$ for normalization. Prove $\mathrm{DiscLe}_{\rm ff}((1+\varepsilon_s)c_B(P)+G(s))$ uniformly in $B$, the pair, and the splitting/expansion data, with an explicit or bounded $G(s)$. Distinguish a proof with uniform $G$ from the stronger printed Ackermann budget. Treat constant families, collisions with multiplicity, and exceptional low-mark cases. If only a stable, split, semistable or genus-zero case follows, prove the strongest such case and exhibit the exact obstruction to removing its hypothesis.

3. At the sign step specify the space, bundle, metric, extension over the punctures, curvature or Euler class, hypotheses and numerical sign. For relative Milnor–Wood identify the lift of peripheral monodromy and its Euler number with the stable marked section's $\psi$-degree. For Schwarz–Yau compute the curvature normalization. For log Miyaoka–Yau exhibit nefness, boundary coefficients and the passage from a surface square to a *section*. For Arakelov–Bost–Chambert-Loir identify the capacity metric and prove a uniform comparison back to the archive's simultaneous marked Laurent witnesses. Choose one route and carry it through. Adjunction gives $\deg x^*\omega=-x^2$ for a smooth section. On $C\times C\to C$, $g(C)\ge2$, compare diagonal and constant sections. On the moving four-pointed line $(\infty;0,1,t^m)$ compute its height, collisions and reduced bad locus. Under $B'\to B$ verify $K_{B'}+S' = \pi^*(K_B+S)+R_{\rm good}$ for $S'=(\pi^{-1}S)_{\rm red}$ up to canonical equivalence. Recompute the *intrinsic* bad set if base change improves reduction. These tests detect a sign error, a repeated different, and charging a tangency order as repeated primes.

### The arithmetic obstruction and the constants

For $\omega=dx/(2y)$ and $m>0$ the least $k$ admitting $p^k\omega^{\otimes m}$ in the base-field `IsIntegralForm` lattice is $\lceil m\alpha\rceil$. Use these three measured endpoints as tests of your proposed metric.

| Curve and place | Base $\alpha$ | Good-field rate in units $v(p)=1$ |
|---|---:|---:|
| $y^2=x^3-x$ at 2 | $7/8$ | $1/2$ |
| $y^2=x^3-2x$ at 2 | $5/4$ | $3/4$ |
| $y^2=x^3+1$ at 3 | $1/4$ | $1/4$ |

Gate B #26 certified the first endpoint by a paper valuation proof and exact computation. For the derivation dual to $\omega$, the extremal DVR has $\nu(2)=8$ and $\nu(\partial u/u)\ge7$ for every $u\ne0$, with equality, while six test functions give the upper bound at every extending valuation. To reconstruct the chart, use $X=x-1$, $u=y/X-1$, $p=u/X-1$, $T=X^2-2$, $Z=T/4$, $z=Z-1$, $s=p/z^2$. The six functions are $y,x^2+1,u,p,T,z$. The two dyadic Swan exponents are 3 and 6. Stable rate plus Swan/12 gives $3/4$ on the first curve. The triadic endpoint has a separate proof with the chart $z=x+1$, $v(z)=1/2$, $v(y)=3/4$. Explain $7/8\ne3/4$ intrinsically. Exhibit descent, a correction or an impossibility theorem for your proposed lattice, including what happens to $2^3\omega^4$ on the second curve. Then derive or disprove a comparison between this local forms contribution and the **signed global disc sum**. Neither a local forms threshold nor a fit to three numbers supplies that comparison. Give the first arithmetic sign/positivity lemma still owed over $\mathbb Q$, test whether it already implies the desired bound on $(\infty;0,1,a/c)$ for primitive $a+b=c$, and list all inputs. Exclude number-field abc, Vojta, Sharp Mordell, any archive placeholder, and any equivalent height inequality as premises. See `SharpMordellConjecture.lean:47-60`, `SharpMordellConjecture.lean:88-105`, and `AbcInequalityRationals.lean:15-18` and `AbcInequalityRationals.lean:38-47`.

Give a symbolic constant ledger with an operation, its input/output bound and a falsifiable reason for each jump. Compare `ack 16 (s+5)` on the line with `ack 19 (s+5)` in positive genus and the $+4s$ forms allowance. Separate the fixed first arguments from iteration depths 22, 23, 24 of $J(G)(b)=G^{[G^{[99]}(b)]}(b)$ starting at $b\mapsto\mathrm{ack}(4b+21,b+5)$. For the relative abc cost put $U=((r+3)!)^{80}(n+2)$ and recover the two outputs $2^{2^{U^2}}$, $2^{U^2}$. Test the all-degrees inner power $U^{r+1}$. For $T_0(x)=x$, $T_{i+1}(x)=2^{T_i(x)}$, explain the certified sandwich $T_6(1000k^8+4)<\mathrm{constantZero}(k)<T_6(1000k^8+5)$ for $k\ge1$. Attribute the stages $3+1+2$ to actual definitions. Distinguish it from the sixfold injectivity threshold $T_6(421)$. Challenge an elimination/Noetherian induction and a determinant explanation to derive a substitution from a second statement, then compare the result with the printed $36m+42$ in sharp Szpiro. Record which constants follow exactly, which are slack upper bounds, and which proposed origins remain open. Sources are `SharpMordellConjecture.lean:9-14`, `SharpMordellConjecture.lean:72-76`, `SharpMordellConjecture.lean:195-203`, `SharpMordellConjecture.lean:592-594`, `SharpMordellConjecture.lean:667-678`, `SharpMordellConjecture.lean:755-772`, `AbcInequalityRelative.lean:25-36`, `AbcInequalityFields.lean:55-68`, `SzpiroConjectureSharp.lean:235-240`, `EffectiveFaltingsCosets.lean:322-355` and `FueterPolyaExplicit.lean:9-17`.

### Exact starter · Python 3.12 and SymPy

This checks the extremal chart identity, fieldwise rounding, the reduced conductor on the moving line, and the inner cost before exponentiation. Extend it with a failing control for the new comparison you propose.

```python
from sympy import Poly, Rational, ceiling, expand, factorial, symbols

s, z, t = symbols("s z t")
Z = 1 + z
U = 1 + 2*Z
p = s*z**2
N = Z + U*p
D = U*(p**2 + 2*p) + 2*Z
F = expand(2*N**2 - U*D**2)
H = Poly((F + s**4*z**8)/2, s, z, domain="ZZ")
assert H.as_expr().subs(z, 0) == -5
assert Poly(F, s, z, modulus=2) == Poly(s**4*z**8, s, z, modulus=2)

triadic = z*(z**2 - 3*z + 3)
assert expand((z-1)**3 + 1 - triadic) == 0
assert expand(triadic.diff(z) - 3*(z-1)**2) == 0
q = Rational
base = [q(7,8), q(5,4), q(1,4)]
stable = [q(1,2), q(3,4), q(1,4)]
assert [ceiling(8*a) for a in base] == [7, 10, 2]
assert [a-b for a,b in zip(base, stable)] == [q(3,8), q(1,2), 0]
assert 8*(stable[0] + q(3,12)) == 6
assert ceiling(4*stable[1]) == 3 < ceiling(4*base[1])
for m in range(1, 10):
    finite_bad = Poly(t**m * (t**m - 1), t).sqf_part().degree()
    assert finite_bad + 1 == m + 2  # infinity also collides
for r in range(1, 5):
    n = 3
    budget = factorial(r+3)**80 * (n+2)
    assert budget**2 == factorial(r+3)**160 * (n+2)**2
    assert (budget**2 == budget**(r+1)) == (r == 1)
print("dyadic and triadic charts, threshold rounding, nine marked lines, four budgets")
```

**Pure-Mathematical Filter Rule.** Only a mathematical contradiction, explicit counterexample or proved obstruction counts against an architecture. Library coverage, formalization cost and time carry no mathematical weight. Return the theorem with proof first, the first failed arithmetic inference with its falsifier second, and the rival/constant verdicts last. Mark each main claim **PROVED**, **COMPUTED** (finite domain specified), **REFUTED** or **OPEN**. State which construction to retire or pursue and the mathematical reason.
