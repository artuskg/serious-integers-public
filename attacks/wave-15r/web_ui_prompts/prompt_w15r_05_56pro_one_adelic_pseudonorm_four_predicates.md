# W15R-05 · Can one adelic unit ball recover all four integral predicates?

**Lane A · P0 · 5.6 Pro**  
Research pin `3cc066b08552bf5cc4bbd45bd9e70845c0efff7f`. Use the original *statements_only.tar* *(private archive)* attached to this session. SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

## 1. Rival hypotheses and predictions

Rival 1 proposes one three-pillar object for Diophantine size, arithmetic geometry and analytic cancellation. Rival 2 proposes a size-normalization or positivity theorem for Items 1–5 and separate mechanisms for Items 6–7 (absolute shtukas and the Stepanov proof). Record the following local predictions before computing. A verdict cuts only the realization whose mathematical prediction fails.

**Rival A — a single model-free pseudonorm.** From a field/ring morphism, marked boundary and differential tensor, a functorial rule returns one ordered size, or one unit-ball submodule of a fixed type. It predicts four proved equivalences, hence score $4-1=3$, and a field-dependent inclusion accepting $8\omega^4$ upstairs only. It must explain the contrast between $dt$ and $dt/t$ at a smooth horizontal place without an externally supplied “use log norms” switch. A pair of indistinguishable legal inputs with opposite required answers cuts that input category for Rival 1.

**Rival B — one size convention, different integral tests.** At $t=0$ a logarithmic derivative accepts $dt/t$, while the ordinary smooth differential lattice rejects it. This predicts that forgetting boundary/valuation-class information loses a receiver. Unramified smooth charts and *all* valuation extensions can also give distinct answers. Its stronger forecast is that, even with the marked boundary supplied, at least two independently chosen operations are necessary. To prove it, exhibit an obstruction on inputs that still retain that boundary. A single natural construction deriving both classes and all four equivalences with only the declared primitive cuts the need for separate tests in this domain.

## 2. Exact mathematical bottleneck

**Archive-imposed.** `IsIntegralForm` tests every allowed Laurent valuation and asks for one log derivative per valuation. `IsLogarithmic` asks for equality to a single pure log tensor times an integral scalar on the function field. `IsDivisorialForm` tests divisorial valuations trivial on the ground field and coordinate charts with a homogeneous factor $x_b^k$. Its nonzero logarithmic determinant witness satisfies a conditional unit restriction at the boundary. `smoothMultipliers` is a *set of base scalars* and uses sums of wedges of ordinary differentials at every essentially finite type formally smooth valuation place containing the specified base. Preserve the actual domains, zero cases, tensor versus exterior powers and both directions of each claimed equivalence.

**Self-imposed.** Give a precise input category, morphisms and a fixed output type. For example, start from an ordered family of differential lattices on valuation rings with tensor/exterior operations. Name every extra freely chosen test class, metric, exhaustive set of generators, boundary mode or independent norm. Standard source data such as the supplied boundary and base algebra may be used. Arbitrary branch dispatch among the four source predicates is four primitives. If a supremum is proposed, prove exactness at its boundary, including nonattained infima and higher-rank valuation groups. For the multiplier receiver return $\{c: \|c\omega\|\le1\}$ from the same output.

Use $E:y^2=x^3-2x$, $\omega=dx/(2y)$. Over $\mathbb Q$ at 2 the threshold is $\lceil5m/4\rceil$. After potential good reduction in the original units $v(2)=1$ it is $3m/4$ for the valuation of the scalar. At $m=4$, $v(8)=3$ is accepted over a good field and rejected over the base. On $y^2=x^3-x$ the corresponding base slope is $7/8$, with stable slope $1/2$. Give a pullback inclusion with its exact direction and explain why a cartesian isometry fails. As a separate numerical test, derive $\rho_2(1/2)=4/3$ as a variational envelope if your construction claims to produce it. It adds no fifth predicate to the score.

At $K=\mathbb Q(t)$, use $O=\mathbb Q[t]_{(t)}$, trivial base absolute value, $R=L=\mathbb Q$. Check the hypotheses making $O$ a `smoothMultipliers` test place over the integer ring. Compare $dt/t$ and $dt$ with $m=g=1$. Identify the boundary datum, if any, making the two readouts legitimate specializations. In dimension two include a nonzero logarithmic Jacobian example and check the unit condition on/off the marked locus. A single general implication earns only the indicated direction.

## 3. Pure-Mathematical Filter Rule

Cut a route only on a contradiction, an explicit counterexample, or a proved obstruction with stated hypotheses. Mathlib coverage, formalization time and unsuccessful searches carry no mathematical weight.

## 4. Executable Python 3.12 + SymPy starter

Author preflight ran this exact block in CPython 3.12.12 with SymPy 1.14.0 in 0.158 s including startup and imports (exit 0, 0 stderr bytes).

```python
from sympy import Matrix, Rational as Q, ceiling, diff, expand, solve, symbols

x, y, u = symbols("x y u", nonzero=True)
m = 4
assert (ceiling(Q(5, 4)*m), ceiling(Q(3, 4)*m)) == (5, 3)
assert 3 < ceiling(Q(7, 8)*m) and 3 >= ceiling(Q(1, 2)*m)
envelope = 2*(1-u) + Q(3, 2)*u**2
optimum, = solve(diff(envelope, u), u)
assert optimum == Q(2, 3) and envelope.subs(u, optimum) == Q(4, 3)
assert expand(envelope - Q(4, 3) - Q(3, 2)*(u-optimum)**2) == 0
# det(d log(x), d log(y)) in the dx wedge dy frame.
witnesses = (x, y)
jac = Matrix([[diff(a, v)/a for v in (x, y)] for a in witnesses])
assert jac.det() == 1/(x*y)
# At the horizontal DVR (x), the coefficient of d log(x) has a simple pole.
from sympy import residue
assert residue(diff(x, x)/x, x, 0) == 1 and residue(1, x, 0) == 0
print("8 omega^4 accepted (base, good):", 3 >= 5, 3 >= 3,
      "rho control", envelope.subs(u, optimum), "Jacobian", jac.det())
```

## 5. Exact archive line citations

`SharpMordellConjecture.lean:88-93` and `SharpMordellConjecture.lean:407-414` specify the two one-witness tests. `BombieriLangHeights.lean:48-52`, `BombieriLangHeights.lean:96-105` and `BombieriLangHeights.lean:156-159` specify divisorial places, the determinant and the unit proviso. `HeightConjecture.lean:151-162` defines regularity and the scalar set. `BogomolovMiyaokaYau.lean:242-248` defines the independent $\rho$ check.

Citations are inclusive lines of the named TAR members under `statements_only/`. All 41/41 member payloads match Git at the research pin. Dispatch privacy scan returned 0 hits.

## 6. Decisive output contract

Return the signature, functoriality diagram, four equivalences or counterexamples, a primitive inventory and **score = number of exactly recovered predicates − number of independent primitives**. State whether score $>0$ and whether the stricter four-from-one target is met. A collision after forgetting a necessary datum falsifies precisely that projection. Credit $\rho$, wild base change and coordinate invariance as checks only after giving their maps.

Label each claim **PROVED** (quantified proof), **COMPUTED** (exact inputs and finite range), **REFUTED** (counterexample or obstruction) or **OPEN** (first missing implication). End with the surviving prediction, the cut, and the explicit falsifier.
