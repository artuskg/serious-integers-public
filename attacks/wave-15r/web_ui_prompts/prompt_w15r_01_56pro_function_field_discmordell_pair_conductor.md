# W15R-01 · Which positivity theorem gives slope one for a marked section?

**Lane D · P0 · 5.6 Pro**  
Research pin `3cc066b08552bf5cc4bbd45bd9e70845c0efff7f`. Use the original *statements_only.tar* *(private archive)* attached to this session. SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

## 1. Rival hypotheses and predictions

Rival 1 proposes one three-pillar object for Diophantine size, arithmetic geometry and analytic cancellation. Rival 2 proposes a size-normalization or positivity theorem for Items 1–5 and separate mechanisms for Items 6–7 (absolute shtukas and the Stepanov proof). Record the following local predictions before computing. A verdict cuts only the realization whose mathematical prediction fails.

**Rival A — a common disc comparison.** The positive-genus coefficient-window metric on the distinguished cotangent line descends from one geometric object. After normalization its degree is at most the stable ψ-degree plus a constant of the allowed complexity. The same comparison should commute with a ramified multisection pullback, with a single different. A family with unbounded positive disc-minus-ψ error cuts this realization of Rival 1.

**Rival B — Euler positivity for Items 1–5.** The degree-one bound for ψ follows from the logarithmic derivative or the relative Euler class without an arithmetic Frobenius leg. It predicts equality on the Belyi graphs below and a defect equal to the off-boundary ramification on the strict control. Its stronger disc version predicts a bound for the product of admissible radii. A counterexample to that product bound cuts the disc version while preserving any ψ theorem actually proved. For the decisive positive-genus test, A predicts a functorial unit-ball comparison from the proposed object. B predicts that the Euler number and reduced conductor alone leave the unit balls undetermined. Seek two realizations with identical retained topological data and inequivalent extremal discs, and check whether the defect survives degree normalization. A common construction deriving the sign and its analytic readout cuts the claim of an independent sign input on this test.

## 2. Exact mathematical bottleneck

**Archive-imposed.** `DiscMordell G` quantifies over a pair consisting of a smooth curve, a distinguished point and a reduced off-point divisor. At complexity `s` it assumes field degree and genus plus divisor degree each at most `s`. It asks for `DiscLe` at $(1+1/(s+1))\,\mathrm{cond}(P)+G(s)$. The designated Ackermann instance has $G(s)=\operatorname{ack}(19,s+5)$. Bad places use good reduction of the *whole* pointed pair. In genus zero the observable is a projective height of root differences. In positive genus it quantifies over expansions and cut-out ideals, with an auxiliary splitting field common to all placewise witnesses.

**Self-imposed analogue.** Fix $\pi:B\to B_0=\mathbb P^1_\mathbb C$ finite of degree $d$ and $F=\mathbb C(B)$. Take $|a|_v=\exp(-\operatorname{ord}_v a)$, all closed places of degree one, and no infinite-place mass. Normalize the finite radii over an auxiliary cover of degree $e$ by $ed$. Use $C_{\log}=(2g(B)-2+\#S)/d$, with $S$ the reduced support of failed smooth proper/étale marked reduction. Also report the literal different normalization $C_{\rm diff}=(\deg R_\pi+\#S)/d=C_{\log}+2$. Fix the convention before using an intercept. Give the analogue of both arms of `DiscLe`. Test slope one first, then the printed slope, size cutoff and intercept. State any stable-range or sign restriction, including $C_{\log}<0$.

1. On the constant line let the moving section be $f:B\to\mathbb P^1$, with fixed marks $0,1,\infty$. Show from the root-difference definition why its degree is $\deg(f)/d$. Compute the divisor of the logarithmic differential $f^*\Omega^1_{\mathbb P^1}(\log\{0,1,\infty\})\to\Omega^1_B(\log S)$. Its degree defect is $2g(B)-2+\#S-\deg f=\deg R_{\rm away}$. Explain the sign and its equality case.
2. Pass to a semistable pointed fibration and then the normalization of a horizontal multisection. Specify the stable model, collision multiplicities, boundary trivializations/rotation terms, and the Euler number $-\sigma^2$ or the curvature inequality with its hypotheses. The companion Milnor–Wood PR #16 supplies a complex benchmark. Separate the closed-base bound and the puncture contributions. A negative Euler characteristic in the opposite sign convention is detectable on the diagonal of $C\times C$, $g(C)\ge2$. Check a ramified base change both over and away from $S$. Derive the map from this stable ψ-metric to the actual monic pole-window disc witnesses, or isolate the failed implication.
3. Over $\mathbb Q$ specialize the four-point line to a positive coprime triple $a+b=c$. Identify exactly which missing degree/sign statement would yield $\log c\le(1+\varepsilon)\log\operatorname{rad}(abc)+O_\varepsilon(1)$. A number-field Euler class, Schwarz–Yau inequality, or adelic product bound needs its own construction. Using any of these with the desired sign as a premise makes the arithmetic conclusion conditional.

## 3. Pure-Mathematical Filter Rule

Cut a route only on a contradiction, an explicit counterexample, or a proved obstruction with stated hypotheses. Mathlib coverage, formalization time and unsuccessful searches carry no mathematical weight.

## 4. Executable Python 3.12 + SymPy starter

Author preflight ran this exact block in CPython 3.12.12 with SymPy 1.14.0 in 0.164 s including startup and imports (exit 0, 0 stderr bytes).

```python
from sympy import Poly, gcd, symbols

t = symbols("t")

def ramification(expr):
    f = Poly(expr, t)
    marked = (f * (f - 1)).sqf_part()
    derivative = f.diff()
    while (shared := gcd(marked, derivative)).degree() > 0:
        derivative = derivative.exquo(shared)
    support = marked.degree() + 1  # the unique pole is infinity
    slack = -2 + support - f.degree()
    assert slack == derivative.degree()
    return f.degree(), support, slack

for n in (2, 3, 7):
    assert ramification(t**n) == (n, n + 2, 0)
assert ramification(t**3 + t) == (3, 7, 2)
# Degree two over the original base; its finite branch value 2 is unmarked.
assert ramification((t**2 + 2)**3) == (6, 9, 1)
print("degree, reduced support, off-boundary defect:",
      [ramification(f) for f in (t**3, t**3+t, (t**2+2)**3)])
```

## 5. Exact archive line citations

`SharpMordellConjecture.lean:25-27` defines prime sum and root-difference height. `SharpMordellConjecture.lean:178-193` gives divisor-disc witnesses and extension scaling. `SharpMordellConjecture.lean:326-344` defines the marked good model. `SharpMordellConjecture.lean:616-626` normalizes the conductor and ψ inequality. `SharpMordellConjecture.lean:638-654` gives both disc arms and diagonal slope. `SharpMordellConjecture.lean:766-769` selects the explicit intercept. `AbcInequalityRationals.lean:15-18` and `AbcInequalityRationals.lean:28-40` fix the arithmetic comparison and its separate explicit constant.

Citations are inclusive lines of the named TAR members under `statements_only/`. All 41/41 member payloads match Git at the research pin. Dispatch privacy scan returned 0 hits.

## 6. Decisive output contract

Return four verdicts for the line, stable ψ, the literal function-field disc analogue, and the arithmetic bridge. Give an inequality with units, uniformity in $s$, equality and strict controls, and the single premise at which each unfinished implication stops. A growing disc excess over the allowed conductor at fixed complexity, with verified nonvacuous charts, falsifies the disc inequality. Equality in the line control falsifies any proposed universal coefficient strictly below one by taking degrees unbounded at fixed base-field degree.

Label each claim **PROVED** (quantified proof), **COMPUTED** (exact inputs and finite range), **REFUTED** (counterexample or obstruction) or **OPEN** (first missing implication). End with the surviving prediction, the cut, and the explicit falsifier.
