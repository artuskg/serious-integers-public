# W13-P01 · Does the unmarked ring lemma imply all seven disc-to-forms estimates?

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

Read `SharpMordellConjecture.lean:44-60` (window and height), `SharpMordellConjecture.lean:88-108` (forms, valuations, mass and extension), `SharpMordellConjecture.lean:294-310` and `SharpMordellConjecture.lean:372-393` (scheme receiver and disc premise). The other receivers are at `SharpMordellConjecture.lean:446-449`, `SharpMordellConjecture.lean:552-555`, `SharpMordellConjecture.lean:582-594` and `SharpMordellConjecture.lean:667-678`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Prove or break the following exact remaining hypothesis R of Module 82. For every $g>0$, number field $F$, $F$-subalgebra $A\subset F((t))$ and real $h$, assume every element of $A$ has order at most zero (use the source convention at zero) and `HeightLe g A h`. For **every** number-field extension $E/F$ and $m>0$ prove
\[
 {\rm FormsLe}(m,A_E,m[E:F](h+c[F:\mathbb Q])),\quad c=\tfrac12\log(256/\pi).
\]
$A_E$ is the coefficientwise generated algebra. R has no smoothness, finite generation, gap-count or geometric-model hypothesis. The existing wrapper substitutes `regularOff j` and weakens $c[F:\mathbb Q]$ to $4r$ when $[F:\mathbb Q]\le r$. Its arithmetic does not establish R.

With the ring predicates open, the exact binder order at fixed $c$ is

```lean
∀ (g : ℕ), 0 < g → ∀ (F : Type) [Field F] [NumberField F]
  (A : Subalgebra F F⸨X⸩) (h : ℝ),
  (∀ f ∈ A, f.order ≤ 0) → HeightLe g A h →
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (m : ℕ), 0 < m →
    FormsLe m (extend A E) (m * finrank F E * (h + c * finrank ℚ F))
```

Test the reach of R on $A=F[t^{-4},t^{-5},t^{-6},t^{-7}]$, which admits the identity window for $g=2$ although it has three gaps and is nonnormal. Determine whether its forms test is vacuous. Then either derive the bounded-fraction and chain-rule lemmas directly from the order filtration and window, or exhibit a pointed algebra with an admissible nonzero form that defeats R. The radius-$1/16$ Cauchy/Koebe estimate is useful only after constructing the required evaluation map.

1. The witness field $K/F$ for discs is existential. Work in a compositum with the independently chosen $E$. Prove order and leading-coefficient preservation for all linear combinations after extension, then transport a pluriform without assuming that the chart is substitution by a global analytic parameter. Treat the derivative of a separating element, inseparable residue extensions where relevant, and the source’s nonzero constant coefficient.
2. At a finite place use the monic orders $2g,\ldots,4g$ to build the bounded-coefficient subalgebra. Prove finite codimension, integrality **and** membership in the correct fraction field before invoking normality of a localization of a completed DVR power-series ring. Explain why integral-over-bounded alone fails for $\sqrt{1+t}$ at 2. Extend the Gauss valuation and pull it back to an actual valuation ring of the entire target Laurent field in the integral-form test. Obtain $|\mu^m\theta(0)|\le1$ with the correct place normalization.
3. At infinity prove injectivity of the evaluation disc on $|t|<1/16$ from the ratio of the consecutive monic windows. Justify holomorphic continuation of each element used, negligible exceptional fibres, and multiplicity in the area formula for the archive’s sum over ring maps. Deduce the submean bound $\pi|\mu|^2|\eta(0)|^{2/m}/256\le1$. Sum over places with local degrees, finite support and descent through the compositum.
4. Try to factor all seven printed allowances through one theorem. The proposed positive-genus rows are 594, 670, 671, 674 and 678. The two genus-zero rows 593 and 677 have a diameter input on a marked line. Test the zero-loss route there and the extra GLB or constant comparison at 593. In particular test a nonsplit degree-two divisor, the `SamePoints` witness, an arbitrary supplied split, and $n=2$. Produce the exact additional comparison if unmarked R alone cannot feed a row. The native bridges are `SharpMordellConjecture.lean:188-203`, `SharpMordellConjecture.lean:218-231` and `SharpMordellConjecture.lean:759-764`.

## Python 3.12 + SymPy starter

```python
from sympy import Rational as Q, log, pi, N

r = Q(1, 16)
tail = r / (1-r)
derivative_tail = (1-r)**-2 - 1
# q = N/(1+b), |N-t| <= |t|*tail, |b| <= tail.
distortion = (derivative_tail + tail) / (1-tail)
distortion += r / ((1-r)**3 * (1-tail)**2)
assert distortion < Q(31, 100)
c = log(1/(pi*r*r))/2
assert 2.20022 < N(c) < 2.20023
# A nontrivial common subfield can make [EK:F] smaller than [E:F][K:F].
for ef, kf, lf in [(2, 2, 2), (2, 3, 6), (4, 6, 12)]:
    assert Q(lf, kf)*kf/Q(lf, ef) == ef
print(distortion, N(c, 16))
```

## Return

Give a proof ledger for R with exact domains of each map and one row per printed allowance with the source hypothesis, target, and coefficient. Decide whether a single uniform theorem suffices, whether it needs marked or genus-zero branches, and exactly where a proposed unconditional proof stops.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
